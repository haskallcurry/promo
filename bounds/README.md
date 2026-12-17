# Promo v1 Bounds

Program size counts retained characters under the [v1 rules](../PROMO.md).

| Data file | Rows and status |
| --- | --- |
| [Busy Beaver](busy-beaver.tsv) | 22 rows for exact source lengths 0 through 21. **All 22 lower bounds `iBB(n) ≥ z` are machine-checked in Lean 4** ([Promo/Bounds.lean](../lean/Promo/Bounds.lean)), including 7 strict improvements over the original provisional values (`n = 10, 11, 15, 16, 17, 18, 19`). |
| [Description length](kolmogorov.tsv) | 10,001 rows for integer outputs 0 through 10,000. Updated with **2,399 strictly shorter Lean-certified upper bounds** (`Kᵢ(z) ≤ n`) from [Promo/Kolmogorov.lean](../lean/Promo/Kolmogorov.lean), which also machine-checks the uniform bound **`Kᵢ(z) ≤ 26` for all `0 ≤ z ≤ 10,000`**. Remaining untouched lower rows are preserved from qualiascript’s provisional data and lack v1 witnesses (for example, exhaustive search shows `iBB(10) = 11` in Promo v1, so the provisional row `12 → 10` is not attainable in v1). |

## Certified Busy Beaver witnesses (`n = 0..21`)

Every row in [busy-beaver.tsv](busy-beaver.tsv) is certified by an explicit length-`n` iPromo witness in [Promo/Bounds.lean](../lean/Promo/Bounds.lean) (also giving `Kᵢ(z) ≤ n` in [Promo/Kolmogorov.lean](../lean/Promo/Kolmogorov.lean)):

| Length | Previous provisional | Certified v1 witness | Certified output |
| ---: | ---: | --- | ---: |
| 0–9 | 0–9 | `+^n` | 0–9 |
| 10 | 10 | `>+<@>+++++` | **11** |
| 11 | 12 | `>+<@>++++++` | **13** |
| 12 | 21 | `++#+#+--#+++` | 21 |
| 13 | 39 | `+#+#+#+--#+++` | 39 |
| 14 | 84 | `+#+#+#+--#++++` | 84 |
| 15 | 155 | `>+<@>#+#+--#+++` | **273** |
| 16 | 340 | `>+<@>#+#+--#++++` | **1,092** |
| 17 | 780 | `>+<@>#+#+--#+++++` | **3,255** |
| 18 | 1,554 | `>+<@>#+#+#+--#++++` | **17,684** |
| 19 | 9,330 | `>+<@>#+#+#+--#+++++` | **81,905** |
| 20 | 2,391,483 | `++#+#+--#+#@+--#@+++` | 2,391,483 |
| 21 | $2^{256} - 2$ | `++#+#+#+--#+#@+--#@++` | $2^{256} - 2$ |

Whether any of the outputs for `n ≥ 11` is maximal remains open. A historical report also describes a length-22 output with more than a million digits; no length-22 program accompanies these data, so that report remains unverified.
