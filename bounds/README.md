# Provisional Promo results

**Status: provisional.** These data are qualiascript’s reported results for iPromo. The tables have no row-by-row proof or optimality certificate. They are preserved as research data. Program size counts retained characters under the [v1 rules](../PROMO.md).

| Data file | Rows and interpretation |
| --- | --- |
| [Busy Beaver](busy-beaver.tsv) | 22 rows for exact source lengths 0 through 21. A pair (n, z) reports a candidate lower bound iBB(n) ≥ z. A larger halting output at that length would improve it. |
| [Description length](kolmogorov.tsv) | 10,001 rows for integer outputs 0 through 10,000. A pair (z, n) reports a candidate upper bound Kᵢ(z) ≤ n. A shorter program returning z would improve it. |

The 21-character program `++#+#+#+--#+#@+--#@++` has a separate [derivation](../PROMO.md#a-checked-busy-beaver-witness) and a regression test. Its output establishes the inequality iBB(21) ≥ 2²⁵⁶ − 2. Whether that output is maximal remains open in this repository.

The largest reported description length in the table is 26. The table alone establishes neither that every reported length is attainable nor that 26 is necessary for any output. A historical report also describes a length-22 output with more than a million digits. No length-22 program or derivation accompanies these data, so that report remains unverified.
