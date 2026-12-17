# Promo v1 bounds

For a fixed length $n$, $iBB(n)$ is the largest output of a halting iPromo word of **exactly** $n$ retained symbols. See the [v1 rules](../PROMO.md) for the alphabet, guards and scheduled head moves.

[Promo.Bounds](../lean/Promo/Bounds.lean) certifies an exact output for every witness in [busy-beaver.tsv](busy-beaver.tsv). Every row gives a lower bound. [Promo.Exact](../lean/Promo/Exact.lean) also rules out all larger outputs through length **8**, proving $iBB(n)=n$ there. A witness alone leaves open whether a different word of the same length can do better.

## Certified Busy Beaver witnesses

The comparison column uses the certified table at `6072022`. Every length from 15 through 21 improves strictly. At length 18 the witness already outputs more than a million decimal digits.

| Length | At `6072022` | iPromo word | Exact output |
| ---: | ---: | --- | ---: |
| 0–9 | $n$ | $n$ copies of `+` | $n$ |
| 10 | 11 | `>+<@>+++++` | 11 |
| 11 | 13 | `>+<@>++++++` | 13 |
| 12 | 21 | `++#+#+--#+++` | 21 |
| 13 | 39 | `+#+#+#+--#+++` | 39 |
| 14 | 84 | `+#+#+#+--#++++` | 84 |
| 15 | 273 | `#++#+--<@+>#+++` | **1,092** |
| 16 | 1,092 | `+#+#+--#+++<+@->` | **265,716** |
| 17 | 3,255 | `>+<@+@@+--#<#>+++` | $3^{52}$ |
| 18 | 17,684 | `>+<@+<+@@+--#<#>++` | $2^{2^{512}-1}$ |
| 19 | 81,905 | `>+<@+<+@@+--#<#>+++` | $3^{(3^{3^{52}}-1)/2}$ |
| 20 | 2,391,483 | `>+<@#>+-->#<#++<+@->` | $R(4,R(1,2))$ |
| 21 | $2^{256}-2$ | `>+#<@#>+-->#<#++<+@->` | $R(60,R(4,2))$ |
| 22 | — | `>+<@#+#>+-->#<#++<+@->` | $R(2^{126}-3,R(124,R(5,R(1,2))))$ |

The `credit` column identifies the contributor of the listed witness. The TSV column `reported_output` contains decimal integers through length 17. Starting at 18 it uses exact expressions with `^` for exponentiation, exact integer division `/` and the function $R$ below. Keep these expressions symbolic. Even the length-18 output would require about $4.04\times 10^{153}$ decimal digits.

## Proving an exact value

The theorem `Promo.Exact.iBB_eq_of_length_le_eight` proves both existence and maximality. It quantifies over all source strings using the retained length and the original [small-step semantics](../lean/Promo/Semantics.lean). Run `cd lean && LEAN_NUM_THREADS=1 lake build Promo.Exact` to check the exhaustive proofs separately.

The upper-bound proof reduces the search before running a program.

- **Remove redundant code.** Missing static targets can be dropped from the decoded instructions. For single-procedure words, cancel adjacent opposite moves and opposite additions. Two dynamic calls made adjacent by this cancellation still cost at least two intervening source symbols.
- **Skip whole families.** When no call can activate, each cell gains at most the number of additions. An entry body with no active call rules out every choice of secondary procedures. A proof that a prefix reenters itself before reaching its end rules out every extension of that decoded prefix.
- **Check the remaining executions.** [SmallUpper.lean](../lean/Promo/SmallUpper.lean) proves finite runs correct and certifies repeated execution with stable call tests, including repeats translated along the tape. Reaching a step limit leaves the case unresolved. Every case must have a proof before the universal upper bound can be derived.

[UpperMultiReflect.lean](../lean/Promo/UpperMultiReflect.lean) splits the finite checks into small declarations that Lean's kernel can verify separately.

## How the programs work

### Lengths 15 and 16

The cell immediately to the left of the head controls dynamic calls. At length 15 the initial `#` skips on zero. The second `#` calls procedure 1 on 2. That procedure decrements to 1, then `<@` reenters main with selector 0. This time the leading `#` runs, producing 3 and leaving selector 1. The next `++#` starts a countdown from 5. During the returns the selector grows past 1, so `@` skips and each remaining `#` triples the head cell. Including the outermost return gives six iterations of $v\mapsto 3(v+1)$ from zero. [SmallRecords.lean](../lean/Promo/SmallRecords.lean) verifies the result.

At length 16 the final `<+@->` temporarily increments the selector. A positive selector makes the call skip, so `-#+++<+@->` simply triples its argument. With a zero selector the dynamic call instead invokes that tripling operation on every return. This gives $F(0)=0$ and $F(k+1)=3(F(k)+3)$. Main runs `+#` twice, producing $F(1)=9$ and then $F(10)=265716$. [Selector.lean](../lean/Promo/Selector.lean) also handles pluses after the dynamic call.

### Lengths 17–19

Let $G_m(x)=1+m+\dots+m^{x-1}$, with $G_m(0)=0$. Procedure 1 is `-#<#>` followed by $m$ pluses. A call on $x$ counts down to zero and makes one call on the cell to its left per return. For three nonnegative cells $x,y,z$ listed **from right to left**, with zeros farther left, the resulting values are

$$
mx,\quad y\,m^x,\quad z\,m^{yG_m(x)}.
$$

The prefix `>+<@` reenters main at cell 1. The inner `@` selects procedure 1 at cell 2 and leaves both cells 1 and 2 equal to $m$. In the short version, the inner `@@` sees a zero guard. The outer `@@` then acts on $(m,m+1,1)$, yielding $A=m^{(m+1)G_m(m)}$ at the output cell. For $m=3$ this is $3^{52}$.

In the longer version, `+<+@@` first produces $A$ in the inner main. The scheduled move left puts the outer main on a blank cell. Its own `+<+@@` acts on $(A,1,1)$ and produces $m^{G_m(A)}$. The two seeds are $512$ and $3^{52}$.

[Cascade.lean](../lean/Promo/Cascade.lean) proves the cell transformation for arbitrary finite rows. [Towers.lean](../lean/Promo/Towers.lean) proves the programs above and a family of length $16+m+3r$. Inserting $r$ copies of `<+@` at the end of main adds $r$ exponentiations with base $m$ in each of the two activations. The theorem `Promo.Towers.million_digits` gives $iBB(n)\ge 10^{1000000}$ for every $n\ge18$.

### Lengths 20–22

Procedure 1 is `->#<#++<+@->`. Consider the head cell $x$ and its right neighbor $y$, with nonnegative values and a blank cell beyond $y$. Write $g(x)=4(2^x-1)$. When $x>0$ the procedure decrements $x$, calls on $y$, then calls on the decremented $x$. Finally it adds two at the head and uses the same temporary selector increment as the length-16 program.

With a positive selector the call maps $(x,y)$ to $(2x,g(2^{x-1}y))$ for $x>0$. With a zero selector the result is $(g(x),R(x,y))$, where

$$
\begin{aligned}
 R(0,y)&=y,\\
 R(k+1,y)&=g\!\left(2^{g(k)+1}R(k,b_k(y))\right),\\
 b_0(y)&=g(y),\qquad b_k(y)=2y\quad(k>0).
\end{aligned}
$$

The initial right-hand value is 2. Each main runs its final `#>` twice, once in each activation, and length 22 also includes an earlier `#` in each activation. The head values at these calls determine how high the output grows. Write $T(1)=2$ and $T(h+1)=2^{T(h)}$. On positive inputs, $R(x,y)$ applies at least $x+1$ successive powers of two to $y$.

| Length | Successive $x$ arguments, in execution order | Certified lower bound |
| ---: | --- | ---: |
| 20 | $1,4$ | $T(8)$ |
| 21 | $4,60$ | $T(67)$ |
| 22 | $1,5,124,2^{126}-3$ | $T(2^{126}+132)$ |

[Hyper.lean](../lean/Promo/Hyper.lean) proves termination and the exact recurrence. [HyperGrowth.lean](../lean/Promo/HyperGrowth.lean) proves the tower inequalities without expanding the outputs.

## Description lengths

A length-$n$ witness for $z$ also proves $K_i(z)\le n$. [Kolmogorov.lean](../lean/Promo/Kolmogorov.lean) proves this for the whole certified table and verifies $K_i(z)\le26$ for every integer from 0 to 10,000. Two shorter words produce the previous length-20 and length-21 records.

| Output | Length | iPromo word |
| ---: | ---: | --- |
| 2,391,483 | 17 | `++#+#+--#<+@->+++` |
| $2^{256}-2$ | 18 | `++#+#+#+--#<+@->++` |

The [description-length TSV](kolmogorov.tsv) retains provisional entries from qualiascript alongside certified improvements, including 2,399 earlier improvements and the new length-15 description of 1,092. The uniform bound of 26 does not certify every smaller number in the file.
