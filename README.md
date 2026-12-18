# btc-truc-check

An offline checker for **BIP 431 — TRUC (Topology Restrictions for
Pinning)**, the v3 transaction policy Bitcoin Core implements and that
Lightning-style contracting protocols rely on for reliable fee-bumping.

The need: TRUC rules are *package* rules. A v3 transaction can look
fine on its own and still be unrelayable because of an unconfirmed
ancestor, a second descendant, or a child that is too large — and the
failure only shows up at broadcast time, which for a time-sensitive
contract spend is exactly when it hurts. Wallet and protocol tooling
therefore has to self-check the whole package beforehand. This tool
does that from raw transactions alone, with no node.

## What it checks (BIP 431, Specification)

For every transaction in a single-transaction or package run:

1. **Replaceability signalling** — reported as a note (a TRUC
   transaction signals replaceability even without BIP 125).
2. **All unconfirmed ancestors of a TRUC transaction must be TRUC, and
   any descendant of an unconfirmed TRUC transaction must be TRUC** —
   violations named with the ancestor's txid.
3. **At most 1 unconfirmed ancestor and 1 unconfirmed descendant.**
4. **Sigop-adjusted virtual size ≤ 10,000 vB.**
5. **A TRUC transaction with an unconfirmed TRUC ancestor must have
   sigop-adjusted virtual size ≤ 1,000 vB.**
6. **Package feerate rule.** An individual TRUC transaction may sit
   below the mempool min relay feerate only within a package that
   meets it. Raw transactions do not carry prevout amounts, so this
   rule is checked only when amounts are supplied with `--amounts`
   (lines `<txid>:<vout> <amount-sats>`; in-package prevout amounts
   come from the parent transactions themselves). The min relay
   feerate defaults to 1 sat/vB (Bitcoin Core's default) and can be
   set with `--minrelay-kvb`. Without complete amounts the rule is
   reported as NOT CHECKED — never as passed.

Package model: a package file lists raw transactions, one per line as
`tx <hex>`. An input whose prevout txid matches another transaction in
the file is an unconfirmed parent inside the package. Prevouts outside
the file are assumed confirmed — a parent that is unconfirmed but not
supplied cannot be seen, and the report's model note says so. Fees
follow the same supply rule: an input's amount is the parent
transaction's output value when the parent is in the file, and
otherwise must be listed in the `--amounts` file; a transaction whose
fee cannot be fully determined keeps rule 6 at NOT CHECKED. Rule 6 is
evaluated over the transaction plus its in-package ancestors and
descendants, using sigop-adjusted vsize, with integer arithmetic.

Sigops are counted from scriptSigs, and from P2SH redeem scripts /
P2WSH witness scripts when prevout scripts are supplied with
`--prevouts` (lines `<txid>:<vout> <scriptpubkey-hex>`), using Bitcoin
Core's counting convention. Without prevout scripts the count is a
lower bound and the report says so. Sigop-adjusted vsize =
max(vsize, sigops × 20).

## Run

```sh
cargo test --offline    # 14 tests (incl. SHA-256 known vectors and the rule-6 fee cases)
cargo run --offline --release -- <rawtx-hex>
cargo run --offline --release -- --package tests-fixtures/package-ok.txt    # exit 0
cargo run --offline --release -- --package tests-fixtures/package-bad.txt   # exit 1, 3 violations
cargo run --offline --release -- --package tests-fixtures/package-fee-ok.txt --amounts tests-fixtures/package-fee-amounts.txt    # exit 0; the 0-fee parent is permitted by rule 6 within the package
cargo run --offline --release -- --package tests-fixtures/package-fee-bad.txt --amounts tests-fixtures/package-fee-amounts.txt   # exit 1, 2 rule-6 violations
```

Exit codes: 0 = no violations, 1 = violations found, 2 = parse/usage
error. The fixture transactions are synthetic (built in the test
suite's builder shape, txids cross-checked against Python hashlib).
No network, no node, no wallet. MIT licensed.

This is a new, separate artifact from the house's BIP 393 descriptor
packet (shelf P536), which keeps its own gates and is untouched here.
