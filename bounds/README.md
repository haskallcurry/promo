# Promo bounds

For a fixed length $n$, $iBB(n)$ is the largest output of a halting iPromo word of **exactly** $n$ retained symbols. See the [language specification](../PROMO.md) for the alphabet, guards, and scheduled head moves.

[Promo.Bounds](../lean/Promo/Bounds.lean) certifies an exact output for every witness in [busy-beaver.tsv](busy-beaver.tsv). Each row establishes a lower bound $iBB(n) \ge z$ (and a matching Kolmogorov upper bound $K_i(z) \le n$); whether a different word of the same length can do better remains open for $n \ge 11$.

## Certified Busy Beaver witnesses (`n = 0..22`)

Starting at length 18, the certified witness outputs far more than a million decimal digits; lengths 20–22 reach power towers of twos of heights $8$, $67$, and $2^{126}+132$.

| Length | Exact output | iPromo witness | Credit |
| ---: | ---: | --- | --- |
| 0–9 | $n$ | `+` repeated $n$ times | alco |
| 10 | 11 | `>+<@>+++++` | alco |
| 11 | 13 | `>+<@>++++++` | alco |
| 12 | 21 | `++#+#+--#+++` | alco |
| 13 | 39 | `+#+#+#+--#+++` | alco |
| 14 | 84 | `+#+#+#+--#++++` | alco |
| 15 | 1,092 | `#++#+--<@+>#+++` | jawn |
| 16 | 265,716 | `+#+#+--#+++<+@->` | jawn |
| 17 | $3^{52}$ | `>+<@+@@+--#<#>+++` | jawn |
| 18 | $2^{2^{512}-1}$ | `>+<@+<+@@+--#<#>++` | jawn |
| 19 | $3^{(3^{3^{52}}-1)/2}$ | `>+<@+<+@@+--#<#>+++` | jawn |
| 20 | $R(4,R(1,2))$ | `>+<@#>+-->#<#++<+@->` | jawn |
| 21 | $R(60,R(4,2))$ | `>+#<@#>+-->#<#++<+@->` | jawn |
| 22 | $R(2^{126}-3,R(124,R(5,R(1,2))))$ | `>+<@#+#>+-->#<#++<+@->` | jawn |

The `witness` and `credit` columns in [busy-beaver.tsv](busy-beaver.tsv) record each program and its contributor (`alco` or `jawn`). The `reported_output` column stores decimal integers through length 17; starting at length 18 it uses exact symbolic expressions with `^` for exponentiation, exact integer division `/`, and the recurrence $R$ defined below (even the length-18 output has roughly $4.04 \times 10^{153}$ decimal digits).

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

## Kolmogorov complexity

For an integer $z$, $K_i(z)$ is the shortest length of a halting iPromo word that outputs $z$. Every halting length-$n$ iPromo witness for $z$ certifies $K_i(z) \le n$.

### Certified bounds in Lean

[Kolmogorov.lean](../lean/Promo/Kolmogorov.lean) machine-checks:

- **Uniform upper bound on $0..10{,}000$:** $K_i(z) \le 25$ for every integer $0 \le z \le 10{,}000$ (`ki_le_25_for_all_upto_10000`).
- **General constructive upper bound:** a verified balanced-Horner encoder using procedure 1 $= \text{\texttt{-\#}}\,{+}^b$ and `<>` as a zero-digit separator, certifying $K_i(z) \le \text{bestBalancedLen}(z)$ for every $z \in \mathbb{N}$ (`bestBalancedLen_kiLe`).
- **Busy Beaver duality:** $K_i(z) \le n$ for every row $(n, z)$ of [busy-beaver.tsv](busy-beaver.tsv) (`all_certified_kolmogorov_bounds`).

### Witness table (`0..10,000`)

[kolmogorov.tsv](kolmogorov.tsv) provides an explicit, verified iPromo witness (`integer`, `length`, `witness`) for all 10,001 integers $0 \le z \le 10{,}000$. Every witness has length at most **25** (median **22**, mean **21.52**; only 106 integers require length 25).

| Witness family | Rows in `kolmogorov.tsv` | Mechanism |
| --- | ---: | --- |
| Balanced-Horner (bases 2–10) | 9,056 | Repeated multiply-and-add via `-#` $+^b$ |
| Self-calling Horner | 617 | `>+<@>` applying a Horner body twice |
| `Selector` | 224 | Dual-mode exponential/linear iteration (`<+@->`) |
| `SmallRecords` | 77 | Self-reentering selector counter (`-<@+>#` $+^m$) |
| Unary & 0-proc self-call | 15 | $+^n$ and `>+<@>` $+^k$ |
| `Cascade` & `Towers` | 12 | Multi-cell exponential cascade (`-#<#>` $+^m$) |
