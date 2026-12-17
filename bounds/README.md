# Promo v1 Bounds

Program length counts all retained characters under the [Promo v1 rules](../PROMO.md).

| Data file | Scope and verification status |
| --- | --- |
| [busy-beaver.tsv](busy-beaver.tsv) | 22 rows for exact lengths `n = 0..21`. **All 22 lower bounds `iBB(n) ≥ z` are machine-checked in Lean 4** ([Promo/Bounds.lean](../lean/Promo/Bounds.lean)), including 7 strict improvements over the original values (`n = 10, 11, 15, 16, 17, 18, 19`). |
| [kolmogorov.tsv](kolmogorov.tsv) | 10,001 rows for integer outputs `z = 0..10,000`. Updated with **2,399 strictly shorter Lean-certified upper bounds** (`Kᵢ(z) ≤ n`) from [Promo/Kolmogorov.lean](../lean/Promo/Kolmogorov.lean), which also machine-checks the uniform bound **`Kᵢ(z) ≤ 26` for all `0 ≤ z ≤ 10,000`**. Untouched rows retain qualiascript's original figures where no shorter certified v1 witness was found; some of those original rows lack v1 witnesses (for example, exhaustive search shows `iBB(10) = 11` in Promo v1, so the historical entry `12 → 10` is not attainable in v1). |

## Certified Busy Beaver witnesses (`n = 0..21`)

Every row in [busy-beaver.tsv](busy-beaver.tsv) is certified by an explicit length-*n* iPromo witness in [Promo/Bounds.lean](../lean/Promo/Bounds.lean), simultaneously proving `iBB(n) ≥ z` and `Kᵢ(z) ≤ n` ([Promo/Kolmogorov.lean](../lean/Promo/Kolmogorov.lean)):

| Length | Original value | Certified v1 witness | Certified output |
| ---: | ---: | --- | ---: |
| 0–9 | 0–9 | `+`ⁿ | 0–9 |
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
| 21 | 2²⁵⁶ − 2 | `++#+#+#+--#+#@+--#@++` | 2²⁵⁶ − 2 |

Whether any of the outputs for `n ≥ 11` is optimal remains open. An earlier report also mentions a length-22 output exceeding one million digits; because no length-22 witness accompanies this repository, it is omitted from the table.
