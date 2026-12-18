//! btc-truc-check — offline checker for BIP 431 (TRUC / v3 transaction
//! policy, "Topology Restrictions for Pinning").
//!
//! Wallets and contracting protocols (Lightning commitment + anchor
//! spends above all) opt into TRUC by setting nVersion=3, but the rules
//! are package rules: a transaction can look fine alone and still be
//! unrelayable because of its unconfirmed ancestors or descendants.
//! This tool checks a raw transaction, or a whole package file, against
//! the BIP 431 specification before broadcast — no node needed.
//!
//! Rules implemented (BIP 431, Specification):
//!   1. A TRUC transaction signals replaceability — reported as a note.
//!   2. All unconfirmed ancestors of a TRUC tx must be TRUC, and any
//!      descendant of an unconfirmed TRUC tx must be TRUC.
//!   3. At most 1 unconfirmed ancestor and 1 unconfirmed descendant.
//!   4. Sigop-adjusted virtual size <= 10,000 vB.
//!   5. A TRUC tx with an unconfirmed TRUC ancestor: sigop-adjusted
//!      virtual size <= 1,000 vB.
//!   6. Package feerate rule: an individual TRUC transaction may sit
//!      below the mempool min relay feerate only within a package that
//!      meets it. Checked when prevout amounts are supplied with
//!      `--amounts` (in-package prevout amounts come from the parent
//!      transactions themselves); otherwise reported as NOT CHECKED,
//!      never as passed.
//!
//! Package model: a package file lists raw transactions, one per line
//! as `tx <hex>`. An input whose prevout txid matches another
//! transaction in the file is an unconfirmed parent inside the package.
//! Prevouts outside the file are assumed confirmed (stated limit: a
//! parent that is unconfirmed but not supplied cannot be seen).
//!
//! Sigops: counted from scriptSigs; with `--prevouts <file>` (lines
//! `<txid>:<vout> <scriptpubkey-hex>`) also from P2SH redeem scripts and
//! P2WSH witness scripts, using Bitcoin Core's counting convention
//! (accurate multisig counts where the key count is a small push).
//! Without prevout scripts, the sigop count is a lower bound and the
//! report says so. Sigop-adjusted vsize = max(vsize, sigops * 20),
//! matching Core's sigop-adjusted weight / 4.
//!
//! Usage:
//!   btc-truc-check <rawtx-hex> [--prevouts file] [--amounts file]
//!   btc-truc-check --package file [--prevouts file] [--amounts file]
//!       [--minrelay-kvb n]
//! `--amounts` lines are `<txid>:<vout> <amount-sats>` for prevouts
//! outside the package; `--minrelay-kvb` is the mempool min relay
//! feerate in sats per 1000 vB (default 1000 = 1 sat/vB).
//! Exit: 0 = no violations found, 1 = violations, 2 = parse/usage error.

mod sha256;

use sha256::{to_hex, txid_hex};
use std::collections::{HashMap, HashSet};
use std::env;
use std::process::ExitCode;

// ---------- parsing ----------

struct Reader<'a> {
    buf: &'a [u8],
    pos: usize,
}
impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8], String> {
        if self.pos + n > self.buf.len() {
            return Err("unexpected end of transaction".into());
        }
        let s = &self.buf[self.pos..self.pos + n];
        self.pos += n;
        Ok(s)
    }
    fn u8(&mut self) -> Result<u8, String> {
        Ok(self.take(1)?[0])
    }
    fn u32(&mut self) -> Result<u32, String> {
        let b = self.take(4)?;
        Ok(u32::from_le_bytes([b[0], b[1], b[2], b[3]]))
    }
    fn u64(&mut self) -> Result<u64, String> {
        let b = self.take(8)?;
        Ok(u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]))
    }
    fn varint(&mut self) -> Result<u64, String> {
        match self.u8()? {
            0xfd => {
                let b = self.take(2)?;
                Ok(u16::from_le_bytes([b[0], b[1]]) as u64)
            }
            0xfe => Ok(self.u32()? as u64),
            0xff => self.u64(),
            v => Ok(v as u64),
        }
    }
    fn varbytes(&mut self) -> Result<Vec<u8>, String> {
        let n = self.varint()? as usize;
        Ok(self.take(n)?.to_vec())
    }
}

#[derive(Clone)]
struct Input {
    prev_txid: String, // display hex
    prev_vout: u32,
    script_sig: Vec<u8>,
    sequence: u32,
    witness: Vec<Vec<u8>>,
}

#[derive(Clone)]
struct Output {
    value: u64,
    script_pubkey: Vec<u8>,
}

#[derive(Clone)]
struct Tx {
    version: i32,
    inputs: Vec<Input>,
    outputs: Vec<Output>,
    #[allow(dead_code)]
    locktime: u32,
    raw: Vec<u8>,       // as supplied (with witness if present)
    stripped: Vec<u8>,  // serialization without marker/flag/witness
    has_witness: bool,
}

fn hex_decode(s: &str) -> Result<Vec<u8>, String> {
    let s = s.trim();
    if s.len() % 2 != 0 {
        return Err("odd-length hex".into());
    }
    (0..s.len() / 2)
        .map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).map_err(|e| e.to_string()))
        .collect()
}

fn parse_tx(raw: &[u8]) -> Result<Tx, String> {
    let mut r = Reader { buf: raw, pos: 0 };
    let version = r.u32()? as i32;
    // Segwit marker/flag: 0x00 0x01 where an input count would be.
    let mut has_witness = false;
    if r.buf.len() > r.pos + 1 && r.buf[r.pos] == 0x00 && r.buf[r.pos + 1] == 0x01 {
        has_witness = true;
        r.pos += 2;
    }
    let n_in = r.varint()? as usize;
    if n_in == 0 || n_in > 100_000 {
        return Err(format!("implausible input count {n_in}"));
    }
    let mut inputs = Vec::new();
    for _ in 0..n_in {
        let mut prev = r.take(32)?.to_vec();
        prev.reverse();
        let prev_txid = to_hex(&prev);
        let prev_vout = r.u32()?;
        let script_sig = r.varbytes()?;
        let sequence = r.u32()?;
        inputs.push(Input { prev_txid, prev_vout, script_sig, sequence, witness: Vec::new() });
    }
    let n_out = r.varint()? as usize;
    if n_out == 0 || n_out > 100_000 {
        return Err(format!("implausible output count {n_out}"));
    }
    let mut outputs = Vec::new();
    for _ in 0..n_out {
        let value = r.u64()?;
        let script_pubkey = r.varbytes()?;
        outputs.push(Output { value, script_pubkey });
    }
    // Stripped serialization ends here if no witness; record the split.
    let stripped_end = r.pos;
    if has_witness {
        for inp in inputs.iter_mut() {
            let n = r.varint()? as usize;
            for _ in 0..n {
                let item = r.varbytes()?;
                inp.witness.push(item);
            }
        }
    }
    let locktime = r.u32()?;
    if r.pos != raw.len() {
        return Err(format!("trailing bytes: parsed {} of {}", r.pos, raw.len()));
    }
    // Rebuild stripped serialization exactly: version + body + locktime.
    let mut stripped = Vec::new();
    stripped.extend_from_slice(&raw[0..4]);
    let body_start = if has_witness { 6 } else { 4 };
    stripped.extend_from_slice(&raw[body_start..stripped_end]);
    stripped.extend_from_slice(&locktime.to_le_bytes());
    Ok(Tx { version, inputs, outputs, locktime, raw: raw.to_vec(), stripped, has_witness })
}

impl Tx {
    fn txid(&self) -> String {
        txid_hex(&self.stripped)
    }
    fn weight(&self) -> usize {
        // weight = stripped * 3 + total (BIP 141)
        self.stripped.len() * 3 + self.raw.len()
    }
    fn vsize(&self) -> usize {
        (self.weight() + 3) / 4
    }
    fn is_truc(&self) -> bool {
        self.version == 3
    }
    fn signals_bip125(&self) -> bool {
        self.inputs.iter().any(|i| i.sequence < 0xfffffffe)
    }
}

// ---------- sigops ----------

/// Count sigops in a script. Accurate multisig counting: a
/// CHECKMULTISIG(VERIFY) counts as the preceding small-int push if one
/// is present, else 20 (Bitcoin Core's convention).
fn count_sigops(script: &[u8]) -> usize {
    let mut count = 0usize;
    let mut i = 0usize;
    let mut last_op = 0u8;
    while i < script.len() {
        let op = script[i];
        i += 1;
        match op {
            0xac | 0xad => count += 1,               // CHECKSIG / CHECKSIGVERIFY
            0xae | 0xaf => {
                // CHECKMULTISIG / CHECKMULTISIGVERIFY
                count += if (0x51..=0x60).contains(&last_op) {
                    (last_op - 0x50) as usize
                } else {
                    20
                };
            }
            0x01..=0x4b => {
                let n = op as usize;
                i += n; // push data
                last_op = 0;
                continue;
            }
            0x4c => { // PUSHDATA1
                if i < script.len() { let n = script[i] as usize; i += 1 + n; }
                last_op = 0;
                continue;
            }
            0x4d => { // PUSHDATA2
                if i + 1 < script.len() { let n = u16::from_le_bytes([script[i], script[i + 1]]) as usize; i += 2 + n; }
                last_op = 0;
                continue;
            }
            0x4e => { // PUSHDATA4
                if i + 3 < script.len() { let n = u32::from_le_bytes([script[i], script[i + 1], script[i + 2], script[i + 3]]) as usize; i += 4 + n; }
                last_op = 0;
                continue;
            }
            _ => {}
        }
        last_op = op;
    }
    count
}

/// Extract the last push of a scriptSig (the redeem script for P2SH).
fn last_push(script: &[u8]) -> Option<Vec<u8>> {
    let mut i = 0usize;
    let mut last = None;
    while i < script.len() {
        let op = script[i];
        i += 1;
        match op {
            0x01..=0x4b => {
                let n = op as usize;
                if i + n > script.len() { return last; }
                last = Some(script[i..i + n].to_vec());
                i += n;
            }
            0x4c => {
                if i >= script.len() { return last; }
                let n = script[i] as usize;
                i += 1;
                if i + n > script.len() { return last; }
                last = Some(script[i..i + n].to_vec());
                i += n;
            }
            0x00 => last = Some(Vec::new()),
            _ => {}
        }
    }
    last
}

fn is_p2sh(spk: &[u8]) -> bool {
    spk.len() == 23 && spk[0] == 0xa9 && spk[1] == 0x14 && spk[22] == 0x87
}
fn is_p2wsh(spk: &[u8]) -> bool {
    spk.len() == 34 && spk[0] == 0x00 && spk[1] == 0x20
}

/// Total sigops for a tx. `prevouts` maps "txid:vout" -> scriptPubKey.
/// Returns (sigops, complete) where complete=false means the count is a
/// lower bound (some prevout scripts were not supplied).
fn tx_sigops(tx: &Tx, prevouts: &HashMap<String, Vec<u8>>) -> (usize, bool) {
    let mut total = 0usize;
    let mut complete = true;
    for inp in &tx.inputs {
        total += count_sigops(&inp.script_sig);
        let key = format!("{}:{}", inp.prev_txid, inp.prev_vout);
        match prevouts.get(&key) {
            Some(spk) if is_p2sh(spk) => {
                if let Some(redeem) = last_push(&inp.script_sig) {
                    total += count_sigops(&redeem);
                }
            }
            Some(spk) if is_p2wsh(spk) => {
                if let Some(ws) = inp.witness.last() {
                    total += count_sigops(ws);
                }
            }
            Some(_) => {}
            None => {
                // Without the prevout script we cannot see a possible
                // P2SH redeem script or P2WSH witness script.
                if !inp.script_sig.is_empty() || inp.witness.len() > 1 {
                    complete = false;
                }
            }
        }
    }
    (total, complete)
}

fn sigop_adjusted_vsize(tx: &Tx, prevouts: &HashMap<String, Vec<u8>>) -> (usize, usize, bool) {
    let (sigops, complete) = tx_sigops(tx, prevouts);
    let adj = tx.vsize().max(sigops * 20);
    (adj, sigops, complete)
}

// ---------- checking ----------

struct Finding {
    level: &'static str, // VIOLATION | NOTE | NOTCHECKED
    msg: String,
}

/// Fee of a transaction in sats, when every input amount is known:
/// an in-package prevout takes its amount from the parent
/// transaction's output; an external prevout needs the `--amounts`
/// map. None when any amount is unknown or outputs exceed inputs.
fn tx_fee(tx: &Tx, txs: &[Tx], by_txid: &HashMap<String, usize>,
          amounts: &HashMap<String, u64>) -> Option<u64> {
    let mut total_in: u128 = 0;
    for inp in &tx.inputs {
        let amt = if let Some(&pi) = by_txid.get(&inp.prev_txid) {
            txs[pi].outputs.get(inp.prev_vout as usize)?.value
        } else {
            *amounts.get(&format!("{}:{}", inp.prev_txid, inp.prev_vout))?
        };
        total_in += amt as u128;
    }
    let total_out: u128 = tx.outputs.iter().map(|o| o.value as u128).sum();
    if total_in < total_out {
        return None;
    }
    u64::try_from(total_in - total_out).ok()
}

fn check_package(txs: &[Tx], prevouts: &HashMap<String, Vec<u8>>,
                 amounts: &HashMap<String, u64>, amounts_given: bool,
                 minrelay_kvb: u64) -> Vec<(String, Vec<Finding>)> {
    let by_txid: HashMap<String, usize> = txs.iter().enumerate().map(|(i, t)| (t.txid(), i)).collect();
    // parent index sets (inside the package only)
    let parents: Vec<HashSet<usize>> = txs.iter().map(|t| {
        t.inputs.iter().filter_map(|inp| by_txid.get(&inp.prev_txid).copied()).collect()
    }).collect();
    let mut ancestors: Vec<HashSet<usize>> = vec![HashSet::new(); txs.len()];
    let mut descendants: Vec<HashSet<usize>> = vec![HashSet::new(); txs.len()];
    for i in 0..txs.len() {
        let mut stack: Vec<usize> = parents[i].iter().copied().collect();
        while let Some(p) = stack.pop() {
            if ancestors[i].insert(p) {
                stack.extend(parents[p].iter().copied());
            }
        }
        for &a in &ancestors[i] {
            descendants[a].insert(i);
        }
    }
    let fees: Vec<Option<u64>> = txs.iter()
        .map(|t| tx_fee(t, txs, &by_txid, amounts)).collect();
    let mut out = Vec::new();
    for (i, tx) in txs.iter().enumerate() {
        let mut f = Vec::new();
        let (adj, sigops, complete) = sigop_adjusted_vsize(tx, prevouts);
        f.push(Finding { level: "NOTE", msg: format!(
            "vsize {} vB, {} inputs, {} outputs, sigops {} ({}), sigop-adjusted vsize {} vB, witness {}",
            tx.vsize(), tx.inputs.len(), tx.outputs.len(), sigops, if complete { "complete" } else { "lower bound — prevout scripts not all supplied" }, adj,
            if tx.has_witness { "present" } else { "absent" }) });
        if tx.is_truc() {
            f.push(Finding { level: "NOTE", msg: "rule 1: TRUC signals replaceability even without BIP125".into() });
            if tx.signals_bip125() {
                f.push(Finding { level: "NOTE", msg: "also signals BIP125 replaceability via sequence".into() });
            }
            // Rule 2: ancestors must all be TRUC
            for &a in &ancestors[i] {
                if !txs[a].is_truc() {
                    f.push(Finding { level: "VIOLATION", msg: format!(
                        "rule 2: unconfirmed ancestor {} is not TRUC (version {})", txs[a].txid(), txs[a].version) });
                }
            }
            // Rule 3: topology limits
            if ancestors[i].len() > 1 {
                f.push(Finding { level: "VIOLATION", msg: format!(
                    "rule 3: {} unconfirmed ancestors in package (limit 1)", ancestors[i].len()) });
            }
            if descendants[i].len() > 1 {
                f.push(Finding { level: "VIOLATION", msg: format!(
                    "rule 3: {} unconfirmed descendants in package (limit 1)", descendants[i].len()) });
            }
            // Rule 4
            if adj > 10_000 {
                f.push(Finding { level: "VIOLATION", msg: format!(
                    "rule 4: sigop-adjusted vsize {adj} vB exceeds 10,000 vB") });
            }
            // Rule 5
            let has_truc_ancestor = ancestors[i].iter().any(|&a| txs[a].is_truc());
            if has_truc_ancestor && adj > 1_000 {
                f.push(Finding { level: "VIOLATION", msg: format!(
                    "rule 5: child of unconfirmed TRUC ancestor has sigop-adjusted vsize {adj} vB, exceeds 1,000 vB") });
            }
            // Rule 6: BIP 431 permits an individual TRUC transaction
            // below the mempool min relay feerate only within a
            // package that meets it. The evaluation set is this
            // transaction plus its in-package ancestors and
            // descendants — the package a node would consider it in.
            // Feerates use sigop-adjusted vsize, matching Core's
            // virtual-size definition; the pass test is integer math.
            if !amounts_given {
                f.push(Finding { level: "NOTCHECKED", msg:
                    "rule 6: package feerate / min-relay treatment needs prevout amounts and fees — not checkable from raw transactions alone".into() });
            } else {
                let mut members: Vec<usize> = vec![i];
                members.extend(ancestors[i].iter().copied());
                members.extend(descendants[i].iter().copied());
                members.sort_unstable();
                members.dedup();
                let mut pkg_fee: u128 = 0;
                let mut pkg_vsize: u128 = 0;
                let mut all_known = true;
                for &m in &members {
                    match fees[m] {
                        Some(fee) => pkg_fee += fee as u128,
                        None => { all_known = false; break; }
                    }
                    let (madj, _, _) = sigop_adjusted_vsize(&txs[m], prevouts);
                    pkg_vsize += madj as u128;
                }
                if !all_known {
                    f.push(Finding { level: "NOTCHECKED", msg:
                        "rule 6: amounts were supplied, but at least one prevout amount in this package is still unknown — package feerate not checked".into() });
                } else {
                    let meets = pkg_fee * 1000 >= (minrelay_kvb as u128) * pkg_vsize;
                    let own_fee = fees[i].unwrap_or(0) as u128;
                    let own_below = own_fee * 1000 < (minrelay_kvb as u128) * (adj as u128);
                    let pkg_rate = pkg_fee as f64 / pkg_vsize as f64;
                    let own_rate = own_fee as f64 / adj as f64;
                    let min_rate = minrelay_kvb as f64 / 1000.0;
                    if meets {
                        if members.len() == 1 {
                            f.push(Finding { level: "NOTE", msg: format!(
                                "rule 6: checked with supplied amounts — feerate {own_rate:.2} sat/vB meets the min relay feerate {min_rate:.2} sat/vB") });
                        } else if own_below {
                            f.push(Finding { level: "NOTE", msg: format!(
                                "rule 6: checked with supplied amounts — individual feerate {own_rate:.2} sat/vB is below the min relay feerate {min_rate:.2} sat/vB, but the package feerate {pkg_rate:.2} sat/vB (package fee {pkg_fee} sats over {pkg_vsize} vB) meets it, as rule 6 permits") });
                        } else {
                            f.push(Finding { level: "NOTE", msg: format!(
                                "rule 6: checked with supplied amounts — package feerate {pkg_rate:.2} sat/vB (package fee {pkg_fee} sats over {pkg_vsize} vB) meets the min relay feerate {min_rate:.2} sat/vB") });
                        }
                    } else if members.len() == 1 {
                        f.push(Finding { level: "VIOLATION", msg: format!(
                            "rule 6: feerate {own_rate:.2} sat/vB (fee {own_fee} sats over {adj} vB) is below the min relay feerate {min_rate:.2} sat/vB and no in-package descendant or ancestor brings it into a package that meets it") });
                    } else {
                        f.push(Finding { level: "VIOLATION", msg: format!(
                            "rule 6: package feerate {pkg_rate:.2} sat/vB (package fee {pkg_fee} sats over {pkg_vsize} vB) is below the min relay feerate {min_rate:.2} sat/vB") });
                    }
                }
            }
        } else {
            // Descendants of a TRUC tx must be TRUC (rule 2, other side).
            for &a in &ancestors[i] {
                if txs[a].is_truc() {
                    f.push(Finding { level: "VIOLATION", msg: format!(
                        "rule 2: non-TRUC transaction descends from unconfirmed TRUC ancestor {}", txs[a].txid()) });
                }
            }
            f.push(Finding { level: "NOTE", msg: format!("not a TRUC transaction (version {}); BIP 431 rules do not apply to it directly", tx.version) });
        }
        out.push((tx.txid(), f));
    }
    out
}

// ---------- main ----------

fn load_amounts(path: &str) -> Result<HashMap<String, u64>, String> {
    let text = std::fs::read_to_string(path).map_err(|e| e.to_string())?;
    let mut map = HashMap::new();
    for line in text.lines() {
        let line = line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let mut parts = line.split_whitespace();
        let key = parts.next().ok_or("bad amounts line")?;
        let amt: u64 = parts.next().ok_or("bad amounts line")?
            .parse().map_err(|_| "bad amount in amounts line".to_string())?;
        map.insert(key.to_string(), amt);
    }
    Ok(map)
}

fn load_prevouts(path: &str) -> Result<HashMap<String, Vec<u8>>, String> {
    let text = std::fs::read_to_string(path).map_err(|e| e.to_string())?;
    let mut map = HashMap::new();
    for line in text.lines() {
        let line = line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let mut parts = line.split_whitespace();
        let key = parts.next().ok_or("bad prevouts line")?;
        let spk = parts.next().ok_or("bad prevouts line")?;
        map.insert(key.to_string(), hex_decode(spk)?);
    }
    Ok(map)
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    let mut package: Option<String> = None;
    let mut prevouts_path: Option<String> = None;
    let mut amounts_path: Option<String> = None;
    let mut minrelay_kvb: u64 = 1000; // Core's default min relay feerate, 1 sat/vB
    let mut single: Option<String> = None;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--package" => { i += 1; package = args.get(i).cloned(); }
            "--prevouts" => { i += 1; prevouts_path = args.get(i).cloned(); }
            "--amounts" => { i += 1; amounts_path = args.get(i).cloned(); }
            "--minrelay-kvb" => {
                i += 1;
                match args.get(i).and_then(|v| v.parse().ok()) {
                    Some(n) => minrelay_kvb = n,
                    None => { eprintln!("--minrelay-kvb needs a non-negative integer"); return ExitCode::from(2); }
                }
            }
            "--help" | "-h" => {
                println!("usage: btc-truc-check <rawtx-hex> | --package <file> [--prevouts <file>] [--amounts <file>] [--minrelay-kvb <n>]");
                return ExitCode::SUCCESS;
            }
            other if other.starts_with("--") => {
                eprintln!("unknown argument: {other}");
                return ExitCode::from(2);
            }
            other => single = Some(other.to_string()),
        }
        i += 1;
    }
    let prevouts = match &prevouts_path {
        Some(p) => match load_prevouts(p) {
            Ok(m) => m,
            Err(e) => { eprintln!("prevouts: {e}"); return ExitCode::from(2); }
        },
        None => HashMap::new(),
    };
    let amounts = match &amounts_path {
        Some(p) => match load_amounts(p) {
            Ok(m) => m,
            Err(e) => { eprintln!("amounts: {e}"); return ExitCode::from(2); }
        },
        None => HashMap::new(),
    };
    let txs: Vec<Tx> = match (&package, &single) {
        (Some(path), _) => {
            let text = match std::fs::read_to_string(path) {
                Ok(t) => t,
                Err(e) => { eprintln!("package: {e}"); return ExitCode::from(2); }
            };
            let mut v = Vec::new();
            for line in text.lines() {
                let line = line.trim();
                if line.is_empty() || line.starts_with('#') {
                    continue;
                }
                let hex = line.strip_prefix("tx ").map(|s| s.trim()).unwrap_or(line);
                match hex_decode(hex).and_then(|b| parse_tx(&b)) {
                    Ok(tx) => v.push(tx),
                    Err(e) => { eprintln!("package parse error: {e}"); return ExitCode::from(2); }
                }
            }
            v
        }
        (None, Some(hex)) => match hex_decode(hex).and_then(|b| parse_tx(&b)) {
            Ok(tx) => vec![tx],
            Err(e) => { eprintln!("parse error: {e}"); return ExitCode::from(2); }
        },
        _ => {
            eprintln!("usage: btc-truc-check <rawtx-hex> | --package <file> [--prevouts <file>] [--amounts <file>] [--minrelay-kvb <n>]");
            return ExitCode::from(2);
        }
    };
    if txs.is_empty() {
        eprintln!("no transactions");
        return ExitCode::from(2);
    }
    let results = check_package(&txs, &prevouts, &amounts, amounts_path.is_some(), minrelay_kvb);
    let mut violations = 0usize;
    for (txid, findings) in &results {
        println!("tx {txid}");
        for f in findings {
            if f.level == "VIOLATION" {
                violations += 1;
            }
            println!("  {} {}", f.level, f.msg);
        }
    }
    println!("VIOLATIONS {violations}");
    if violations > 0 { ExitCode::from(1) } else { ExitCode::SUCCESS }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn varint(n: u64) -> Vec<u8> {
        if n < 0xfd { vec![n as u8] }
        else if n <= 0xffff { let mut v = vec![0xfd]; v.extend_from_slice(&(n as u16).to_le_bytes()); v }
        else { let mut v = vec![0xfe]; v.extend_from_slice(&(n as u32).to_le_bytes()); v }
    }

    /// Build a minimal raw tx: inputs spending `parents` (display txids),
    /// one 0-value OP_RETURN-ish output with a script of `pad` bytes.
    fn build_tx(version: i32, parents: &[String], pad: usize, script_sig: Vec<u8>) -> Vec<u8> {
        build_tx2(version, parents, pad, script_sig, 0)
    }

    /// Same builder with a chosen output value (for fee tests).
    fn build_tx2(version: i32, parents: &[String], pad: usize, script_sig: Vec<u8>, out_value: u64) -> Vec<u8> {
        let mut v = Vec::new();
        v.extend_from_slice(&(version as u32).to_le_bytes());
        v.extend_from_slice(&varint(parents.len() as u64));
        for p in parents {
            let mut b = hex_decode(p).unwrap();
            b.reverse();
            v.extend_from_slice(&b);
            v.extend_from_slice(&0u32.to_le_bytes());
            v.extend_from_slice(&varint(script_sig.len() as u64));
            v.extend_from_slice(&script_sig);
            v.extend_from_slice(&0xfffffffd_u32.to_le_bytes()); // BIP125-signalling sequence
        }
        if parents.is_empty() {
            // coinbase-like single input with null prevout
            // (handled by caller not using this path)
            unreachable!()
        }
        v.extend_from_slice(&varint(1));
        v.extend_from_slice(&out_value.to_le_bytes());
        let spk = vec![0x51u8; pad.max(1)]; // OP_1 repeated: harmless filler script
        v.extend_from_slice(&varint(spk.len() as u64));
        v.extend_from_slice(&spk);
        v.extend_from_slice(&0u32.to_le_bytes());
        v
    }

    fn fake_parent_txid(seed: u8) -> String {
        to_hex(&[seed; 32])
    }

    #[test]
    fn parses_and_sizes_a_v3_tx() {
        let raw = build_tx(3, &[fake_parent_txid(7)], 10, vec![]);
        let tx = parse_tx(&raw).unwrap();
        assert_eq!(tx.version, 3);
        assert!(tx.is_truc());
        assert_eq!(tx.vsize(), tx.raw.len()); // no witness: vsize == size
        assert!(tx.signals_bip125());
    }

    #[test]
    fn single_truc_tx_passes() {
        let raw = build_tx(3, &[fake_parent_txid(7)], 10, vec![]);
        let tx = parse_tx(&raw).unwrap();
        let res = check_package(&[tx], &HashMap::new(), &HashMap::new(), false, 1000);
        assert!(res[0].1.iter().all(|f| f.level != "VIOLATION"));
    }

    #[test]
    fn truc_parent_child_within_limits_passes() {
        let parent_raw = build_tx(3, &[fake_parent_txid(7)], 10, vec![]);
        let parent = parse_tx(&parent_raw).unwrap();
        let child_raw = build_tx(3, &[parent.txid()], 10, vec![]);
        let child = parse_tx(&child_raw).unwrap();
        let res = check_package(&[parent, child], &HashMap::new(), &HashMap::new(), false, 1000);
        assert!(res.iter().all(|(_, fs)| fs.iter().all(|f| f.level != "VIOLATION")),
            "{:?}", res.iter().map(|(_, fs)| fs.iter().map(|f| f.msg.clone()).collect::<Vec<_>>()).collect::<Vec<_>>());
    }

    #[test]
    fn grandchild_breaks_rule3() {
        let p_raw = build_tx(3, &[fake_parent_txid(7)], 10, vec![]);
        let p = parse_tx(&p_raw).unwrap();
        let c_raw = build_tx(3, &[p.txid()], 10, vec![]);
        let c = parse_tx(&c_raw).unwrap();
        let g_raw = build_tx(3, &[c.txid()], 10, vec![]);
        let g = parse_tx(&g_raw).unwrap();
        let res = check_package(&[p, c, g], &HashMap::new(), &HashMap::new(), false, 1000);
        let msgs: Vec<String> = res.iter().flat_map(|(_, fs)| fs.iter().map(|f| f.msg.clone())).collect();
        assert!(msgs.iter().any(|m| m.contains("rule 3")), "{msgs:?}");
    }

    #[test]
    fn non_truc_child_of_truc_breaks_rule2() {
        let p_raw = build_tx(3, &[fake_parent_txid(7)], 10, vec![]);
        let p = parse_tx(&p_raw).unwrap();
        let c_raw = build_tx(2, &[p.txid()], 10, vec![]);
        let c = parse_tx(&c_raw).unwrap();
        let res = check_package(&[p, c], &HashMap::new(), &HashMap::new(), false, 1000);
        let msgs: Vec<String> = res.iter().flat_map(|(_, fs)| fs.iter().map(|f| f.msg.clone())).collect();
        assert!(msgs.iter().any(|m| m.contains("rule 2")), "{msgs:?}");
    }

    #[test]
    fn oversize_child_breaks_rule5() {
        let p_raw = build_tx(3, &[fake_parent_txid(7)], 10, vec![]);
        let p = parse_tx(&p_raw).unwrap();
        // child padded past 1,000 vB
        let c_raw = build_tx(3, &[p.txid()], 1200, vec![]);
        let c = parse_tx(&c_raw).unwrap();
        assert!(c.vsize() > 1000);
        let res = check_package(&[p, c], &HashMap::new(), &HashMap::new(), false, 1000);
        let msgs: Vec<String> = res.iter().flat_map(|(_, fs)| fs.iter().map(|f| f.msg.clone())).collect();
        assert!(msgs.iter().any(|m| m.contains("rule 5")), "{msgs:?}");
    }

    #[test]
    fn sigop_adjustment_uses_max() {
        // scriptSig full of OP_CHECKSIG (0xac): 60 sigops -> adj >= 1200
        let raw = build_tx(3, &[fake_parent_txid(7)], 10, vec![0xac; 60]);
        let tx = parse_tx(&raw).unwrap();
        let (adj, sigops, _) = sigop_adjusted_vsize(&tx, &HashMap::new());
        assert_eq!(sigops, 60);
        assert_eq!(adj, 1200);
    }

    fn amounts_of(pairs: &[(&str, u64)]) -> HashMap<String, u64> {
        pairs.iter().map(|(k, v)| (k.to_string(), *v)).collect()
    }

    #[test]
    fn rule6_not_checked_without_amounts() {
        let raw = build_tx(3, &[fake_parent_txid(7)], 10, vec![]);
        let tx = parse_tx(&raw).unwrap();
        let res = check_package(&[tx], &HashMap::new(), &HashMap::new(), false, 1000);
        assert!(res[0].1.iter().any(|f| f.level == "NOTCHECKED" && f.msg.contains("rule 6")),
            "{:?}", res[0].1.iter().map(|f| f.msg.clone()).collect::<Vec<_>>());
    }

    #[test]
    fn rule6_zero_fee_parent_permitted_within_package() {
        // Parent pays 0 fee (input 50_000, output 50_000); the child
        // CPFP-bumps it with a 200-sat fee. Each tx is 70 vB, so the
        // package feerate is 200/140 = 1.43 sat/vB >= 1 sat/vB.
        let ext = format!("{}:0", fake_parent_txid(7));
        let amounts = amounts_of(&[(&ext, 50_000)]);
        let p_raw = build_tx2(3, &[fake_parent_txid(7)], 10, vec![], 50_000);
        let p = parse_tx(&p_raw).unwrap();
        let c_raw = build_tx2(3, &[p.txid()], 10, vec![], 49_800);
        let c = parse_tx(&c_raw).unwrap();
        let res = check_package(&[p, c], &HashMap::new(), &amounts, true, 1000);
        let all: Vec<&Finding> = res.iter().flat_map(|(_, fs)| fs.iter()).collect();
        assert!(all.iter().all(|f| f.level != "VIOLATION"),
            "{:?}", all.iter().map(|f| f.msg.clone()).collect::<Vec<_>>());
        // The parent's own finding must carry the rule-6 permission.
        assert!(res[0].1.iter().any(|f| f.level == "NOTE" && f.msg.contains("rule 6")
            && f.msg.contains("below the min relay feerate") && f.msg.contains("meets it")),
            "{:?}", res[0].1.iter().map(|f| f.msg.clone()).collect::<Vec<_>>());
    }

    #[test]
    fn rule6_package_below_minrelay_violates() {
        // Same shape, but the child pays only 50 sats: package feerate
        // 50/140 = 0.36 sat/vB < 1 sat/vB. Both members are flagged.
        let ext = format!("{}:0", fake_parent_txid(7));
        let amounts = amounts_of(&[(&ext, 50_000)]);
        let p_raw = build_tx2(3, &[fake_parent_txid(7)], 10, vec![], 50_000);
        let p = parse_tx(&p_raw).unwrap();
        let c_raw = build_tx2(3, &[p.txid()], 10, vec![], 49_950);
        let c = parse_tx(&c_raw).unwrap();
        let res = check_package(&[p, c], &HashMap::new(), &amounts, true, 1000);
        let r6_violations = res.iter().flat_map(|(_, fs)| fs.iter())
            .filter(|f| f.level == "VIOLATION" && f.msg.contains("rule 6")).count();
        assert_eq!(r6_violations, 2);
    }

    #[test]
    fn rule6_standalone_below_minrelay_violates() {
        // A lone TRUC tx paying 10 sats over 70 vB (0.14 sat/vB), with
        // no in-package package to carry it, violates rule 6.
        let ext = format!("{}:0", fake_parent_txid(9));
        let amounts = amounts_of(&[(&ext, 10_000)]);
        let raw = build_tx2(3, &[fake_parent_txid(9)], 10, vec![], 9_990);
        let tx = parse_tx(&raw).unwrap();
        let res = check_package(&[tx], &HashMap::new(), &amounts, true, 1000);
        assert!(res[0].1.iter().any(|f| f.level == "VIOLATION" && f.msg.contains("rule 6")),
            "{:?}", res[0].1.iter().map(|f| f.msg.clone()).collect::<Vec<_>>());
    }

    #[test]
    fn rule6_partial_amounts_stay_not_checked() {
        // Amounts mode is on but the external prevout amount is
        // missing: the fee is unknown, so rule 6 stays NOT CHECKED
        // and is never reported as passed or failed.
        let p_raw = build_tx2(3, &[fake_parent_txid(7)], 10, vec![], 50_000);
        let p = parse_tx(&p_raw).unwrap();
        let c_raw = build_tx2(3, &[p.txid()], 10, vec![], 49_800);
        let c = parse_tx(&c_raw).unwrap();
        let res = check_package(&[p, c], &HashMap::new(), &HashMap::new(), true, 1000);
        let all: Vec<&Finding> = res.iter().flat_map(|(_, fs)| fs.iter()).collect();
        assert!(all.iter().all(|f| !(f.level == "VIOLATION" && f.msg.contains("rule 6"))));
        assert!(all.iter().any(|f| f.level == "NOTCHECKED" && f.msg.contains("rule 6")
            && f.msg.contains("not checked")));
    }

    #[test]
    fn multisig_accurate_count() {
        // OP_2 <pk> <pk> OP_2 OP_CHECKMULTISIG: last small push before ae is 2
        let script = vec![0x52, 0xac, 0xac, 0x52, 0xae];
        // count: two CHECKSIG (from 0xac bytes as data? no—they are opcodes here)
        // Our counter walks opcodes: 0x52 push-n, 0xac +1, 0xac +1, 0x52, 0xae +2 = 4
        assert_eq!(count_sigops(&script), 4);
    }
}
