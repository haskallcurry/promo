# Promo bounds

For a fixed length $n$, $iBB(n)$ is the largest output of a halting iPromo word of **exactly** $n$ retained symbols. See the [language specification](../PROMO.md) for the alphabet, guards, and scheduled head moves.

[Promo.Bounds](../lean/Promo/Bounds.lean) certifies an exact output for every witness in [busy-beaver.tsv](busy-beaver.tsv). [Promo.Exact](../lean/Promo/Exact.lean) also rules out all larger outputs through length 10, proving **$iBB(n)=n$ for $0\le n\le9$** and **$iBB(10)=11$**. For lengths 11–22 the table gives lower bounds.

## Certified Busy Beaver witnesses (`n = 0..22`)

The 15-symbol word returns **268,435,428**, more than the length-20 bound in `6072022`. One extra `+` gives a result with more than $10^{17}$ decimal digits. At length 17 the output reaches at least a tower of twos of height 28. The theorems `record_15_gt_upstream` through `record_22_gt_upstream` in [Promo.Bounds](../lean/Promo/Bounds.lean) prove strict improvements at all eight lengths over the table at `336ef89`.

| Length | Exact output | iPromo witness | Credit |
| ---: | ---: | --- | --- |
| 0–9 | $n$ | `+` repeated $n$ times | alco |
| 10 | 11 | `>+<@>+++++` | alco |
| 11 | 13 | `>+<@>++++++` | alco |
| 12 | 21 | `++#+#+--#+++` | alco |
| 13 | 39 | `+#+#+#+--#+++` | alco |
| 14 | 84 | `+#+#+#+--#++++` | alco |
| 15 | **268,435,428** | `#++#<+--<@+>#++` | jawn |
| 16 | $2^{2^{60}-55}-2^{60}+55$ | `#+++#<+--<@+>#++` | jawn |
| 17 | $W(1,1)$ | `#+<@>#<+--<@+>#++` | jawn |
| 18 | $W(2,1)$ | `#++<@>#<+--<@+>#++` | jawn |
| 19 | $W(3,1)$ | `#+++<@>#<+--<@+>#++` | jawn |
| 20 | $W(1,2)$ | `#+<@><@>#<+--<@+>#++` | jawn |
| 21 | $W(2,2)$ | `#++<@><@>#<+--<@+>#++` | jawn |
| 22 | $W(3,2)$ | `#+++<@><@>#<+--<@+>#++` | jawn |

The `witness` and `credit` columns in [busy-beaver.tsv](busy-beaver.tsv) record each program and its contributor (`alco` or `jawn`). The `reported_output` column stores decimal integers through length 15. It uses `^` for exponentiation at length 16 and the recurrence $W(k,r)$ below at lengths 17–22. Keep these values symbolic.

## Proving an exact value

The theorems `Promo.Exact.iBB_eq_of_length_le_nine` and `Promo.Exact.iBB_10` prove both existence and maximality. They quantify over arbitrary source strings using the retained length and the original [small-step semantics](../lean/Promo/Semantics.lean). Run `cd lean && LEAN_NUM_THREADS=1 lake build Promo.Exact` to check the exhaustive proofs separately.

Length 10 is the first time a program can beat a row of pluses. In `>+<@>+++++`, the `@` calls main once on cell 1. The inner `>+<` puts a 1 in cell 2 and returns to cell 1. Its selector is 1, so the next `@` skips. The five trailing pluses run twice on cell 2, once in each activation, giving $1+5+5=11$. [The single-procedure proof](../lean/Promo/UpperSearch/Ten.lean) caps every halting output at 11. [The multi-procedure proof](../lean/Promo/UpperMultiTen.lean) gives the stronger bound of 10 when the source has at least one `+-` separator.

The upper-bound proof first separates single-procedure words from words containing a procedure separator. Both searches can discard whole families before simulating a candidate.

- **Remove redundant code.** Missing static targets can be dropped from the decoded instructions. Cancel adjacent opposite moves and opposite additions. Two dynamic calls made adjacent by cancellation still cost at least two intervening source symbols. In a single procedure, negating all additions negates the output, so checking an absolute bound covers both signs.
- **Skip whole families.** When no call can activate, each cell gains at most the number of additions. An entry body with no active call rules out every choice of secondary procedures. A proof that a prefix reenters itself before reaching its end rules out every extension of that decoded prefix.
- **Bound recursive bodies directly.** A single body with one dynamic call and otherwise only unit moves and writes has absolute output at most $\max(n,1+\lfloor (n-1)^2/8\rfloor)$ at positive cost $n$ whenever it halts. [UpperSingleCall.lean](../lean/Promo/UpperSingleCall.lean) bounds the writes on descent and return. This gives bounds of 9, 11 and 13 at costs 9, 10 and 11.
- **Check which cells a call can change.** [UpperGeometry.lean](../lean/Promo/UpperGeometry.lean) checks both tape orientations. If all nested writes must miss the final cell, only the entry body's own additions can contribute to the output.
- **Check the remaining executions.** [SmallUpper.lean](../lean/Promo/SmallUpper.lean) proves finite runs correct and certifies repeated execution with stable call tests, including repeats translated along the tape. Reaching a step limit leaves the case unresolved. Every case must have a proof before the universal upper bound can be derived.

[UpperMultiReflect.lean](../lean/Promo/UpperMultiReflect.lean) splits the finite checks into small declarations that Lean's kernel can verify separately.

### How much the checks exclude

[UpperStats.lean](../lean/UpperStats.lean) counts the search after normalization. These figures measure work in the search trees. Several sources can reduce to the same body, and a single prefix can eliminate many completions. The proofs do not depend on these counts.

| Single-procedure budget | Nodes visited | No active call possible | Divergent prefixes | One-call bounds | Geometry bounds | Execution checks |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 9 | 103,018 | 36,441 | 1,742 | 2,353 | 8,824 | 3,200 |
| 10 | 438,798 | 151,876 | 6,650 | 8,214 | 43,892 | 18,921 |

The columns for inactive calls and divergent prefixes count branches cut off before all their extensions are generated. The final three columns count bodies handled by specific checks. Nodes with no active call can also finish immediately.

For multiple procedures with total cost at most 10, the diagnostic counts 2,321,194 candidate tables where main can make a call. Cancellation and requiring some code in the secondary procedures reduce that to 1,084,692. After the other checks, 626,576 reach the general execution checker. These counts include smaller costs that the length-10 proof can reuse from earlier certificates.

To reproduce the figures after building `Promo.Exact`, run `cd lean && LEAN_NUM_THREADS=1 lake env lean UpperStats.lean` from the project root.

## How the programs work

### Lengths 15 and 16

For $k\ge 2$, write `#`, then $k$ copies of `+`, then `#<+--<@+>#++`. This gives $k+13$ symbols. The separator `+-` leaves procedure 1 equal to `-<@+>#++`. The output is $D(k)$, where

$$
\begin{aligned}
a(x)&=2^{x+1}-1-x,\\
B_k(0)&=a(k+2),\\
B_k(i+1)&=2^{b+2}-1-b+k,\qquad b=B_k(i),\\
D(k)&=a(B_k(k-2)).
\end{aligned}
$$

For example, $B_2(0)=27$, so $D(2)=2^{28}-28=268435428$. Adding one `+` gives $B_3(0)=58$ and $B_3(1)=2^{60}-56$. The last application of $a$ gives the length-16 output in the table (`record_16_output_eq`).

The key is the cell immediately left of the head. Procedure 1 reads it as the selector for `@`. If the head holds $x\ge 0$, the selector determines how a call to procedure 1 changes the pair.

- **Selector at least 2.** The dynamic target is missing. Each recursive step raises the selector by one, and each return adds two to the head. The pair $(s,x)$ becomes $(s+x,2x)$.
- **Selector 1.** For $x>0$, the dynamic call recurses on $x-1$ until the guard is zero. On return, `+>` raises the selector past 1, so `#++` doubles the current head value and adds two. The pair becomes $(a(x),f(x))$ with $f(x)=2^{x+1}-2$.
- **Selector 0 with blank tape farther left.** On input 1 the pair becomes $(1,2)$. On a larger input the dynamic call reenters main on the decremented value. Main ends with `<`, so the scheduled left move lands on a fresh blank cell. The next `+>` sets the blank cell to 1 and moves right to the selector that main left behind. The following `#` uses that 1 as its new selector.

The innermost reentry on 1 sets up $(1,2)$, adds $k$ to the head, and calls procedure 1 to obtain selector $B_k(0)$. After the scheduled move and `+>#++`, the new pair is $(a(b),f(b)+2)$ for $b=B_k(0)$. Each outer reentry now adds $k$ to the head and uses the first rule. The new selector is $a(b)+f(b)+2+k=B_k(i+1)$ for $b=B_k(i)$. Main's final `<` reads the last selector.

[DriftRecords.lean](../lean/Promo/DriftRecords.lean) proves termination and the output formula. [DriftGrowth.lean](../lean/Promo/DriftGrowth.lean) proves that $D(k)$ is at least $k-1$ iterated powers of two starting at $a(k+2)$. The theorem `ten_pow_seventeen_digits_from_sixteen` gives $iBB(n)\ge 10^{10^{17}}$ for every $n\ge16$.

### Lengths 17–22

Take the preceding word and insert $r$ copies of `<@>` just before the last `#<` in main. With $k\ge 1$ pluses and $r\ge 1$ copies this costs $13+k+3r$ symbols. For example, the word at length 17 is `#+<@>#<+--<@+>#++`.

Each `<@>` can call main on the current cell. The dynamic call schedules a left move upon return. The following `>` cancels that move and leaves the head on the result, with fresh blank cells to its left. This lets the next call use the result as its recursion depth.

To compute the exact output, first define $A_k(i)$ as the value returned by main on a head value $i+1$ with blank cells to the left. Using $a$ and $f$ from the preceding section,

$$
\begin{aligned}
A_k(0)&=a(k+2)+f(k+2)=2^{k+4}-k-5,\\
A_k(i+1)&=a(b)+f(b)+2+k=2^{b+2}-1-b+k,\qquad b=A_k(i).
\end{aligned}
$$

On input 1 the initial `#` sets up $(1,2)$. After the $k$ pluses, the first `<@>` invokes procedure 1, giving $(a(k+2),f(k+2))$. Now the selector is at least 2, so any further dynamic calls skip. The final `#<` adds the head value to the selector and reads it. On input $i+2$, the initial `#` first reenters main on $i+1$. The return code produces the pair $(a(b),f(b)+2)$. The $k$ pluses and final `#<` give the second equation.

Starting from a blank tape instead, main leaves $k$ under the head before its first `<@>`. Write $H_k(j)$ for the value after $j$ copies of this block. The final `#<` uses that value to start one more recursion. The exact output $W(k,r)$ is

$$
\begin{aligned}
H_k(0)&=k, & H_k(j+1)&=A_k(H_k(j)-1),\\
W(k,r)&=a(A_k(H_k(r)-2)).
\end{aligned}
$$

[Promo.NestedRecords](../lean/Promo/NestedRecords.lean) verifies this construction for every positive $k,r$. [Promo.NestedGrowth](../lean/Promo/NestedGrowth.lean) proves that **every** such word reaches a tower of twos of height at least $H_k(r)+2$ (`iBB_ge_tetration_iter`). Here $T(1)=2$ and $T(h+1)=2^{T(h)}$.

| Length | Depth $H_k(r)$ | Lower bound |
| ---: | --- | --- |
| 17 | $H_1(1)=26$ | $T(28)$ |
| 18 | $H_2(1)=2^{59}-56$ | $T(2^{59}-54)$ |
| 19 | $H_3(1)=A_3(2)$ | $T(2^{256}+2)$ |
| 20 | $H_1(2)=A_1(25)$ | $T(A_1(25)+2)$ |
| 21 | $H_2(2)=A_2(2^{59}-57)$ | $T(H_2(2)+2)$ |
| 22 | $H_3(2)=A_3(A_3(2)-1)$ | $T(H_3(2)+2)$ |

The one-pass bound $T(2^{256}+2)$ holds for every $k\ge3$, so it also gives a uniform result for every length $n\ge19$ (`iBB_ge_tower_pow256_add_two`). [HyperUpper.lean](../lean/Promo/HyperUpper.lean) gives an upper bound on the earlier length-21 and length-22 **witness outputs**, allowing Lean to prove the new outputs are strictly larger.

### Earlier witnesses at lengths 20–22

Procedure 1 is `->#<#++<+@->`. Consider the head cell $x$ and its right neighbor $y$, with nonnegative values and a blank cell beyond $y$. Write $g(x)=4(2^x-1)$. When $x>0$ the procedure decrements $x$, calls on $y$, then calls on the decremented $x$. Finally it adds two at the head and uses a temporary increment of the selector.

With a positive selector the call maps $(x,y)$ to $(2x,g(2^{x-1}y))$ for $x>0$. With a zero selector the result is $(g(x),R(x,y))$, where

$$
\begin{aligned}
 R(0,y)&=y,\\
 R(k+1,y)&=g\!\left(2^{g(k)+1}R(k,b_k(y))\right),\\
 b_0(y)&=g(y),\qquad b_k(y)=2y\quad(k>0).
\end{aligned}
$$

The main bodies at lengths 20, 21 and 22 were `>+<@#>`, `>+#<@#>` and `>+<@#+#>`, respectively. The initial right-hand value is 2. Main runs twice. Each activation executes the final `#>`, and at length 22 it also executes an earlier `#`. The head values at these calls determine how high the output grows. For $x,y>0$, $R(x,y)$ applies at least $x+1$ successive powers of two to $y$.

| Length | Successive $x$ arguments, in execution order | Certified lower bound for this family |
| ---: | --- | ---: |
| 20 | $1,4$ | $T(8)$ |
| 21 | $4,60$ | $T(67)$ |
| 22 | $1,5,124,2^{126}-3$ | $T(2^{126}+132)$ |

[Hyper.lean](../lean/Promo/Hyper.lean) proves termination and the exact recurrence. [HyperGrowth.lean](../lean/Promo/HyperGrowth.lean) proves the tower inequalities without expanding the outputs. At length 20, `>+<@#>+-->#<#++<+@->` yields $R(4,R(1,2))$. The theorem `hyper_output20_lt_output_seven` proves that $D(7)$ is larger.

### Earlier selector witnesses

The word `#++#+--<@+>#+++` gives a shorter description of 1,092. The cell immediately to the left of the head controls dynamic calls. At length 15 the initial `#` skips on zero. The second `#` calls procedure 1 on 2. That procedure decrements to 1, then `<@` reenters main with selector 0. This time the leading `#` runs, producing 3 and leaving selector 1. The next `++#` starts a countdown from 5. During the returns the selector grows past 1, so `@` skips and each remaining `#` triples the head cell. Including the outermost return gives six iterations of $v\mapsto 3(v+1)$ from zero. [SmallRecords.lean](../lean/Promo/SmallRecords.lean) verifies the result.

In `+#+#+--#+++<+@->` the final `<+@->` temporarily increments the selector. A positive selector makes the call skip, so `-#+++<+@->` simply triples its argument. With a zero selector the dynamic call instead invokes that tripling operation on every return. This gives $F(0)=0$ and $F(k+1)=3(F(k)+3)$. Main runs `+#` twice, producing $F(1)=9$ and then $F(10)=265716$. [Selector.lean](../lean/Promo/Selector.lean) also handles pluses after the dynamic call.

### Earlier cascade witnesses

The previous length-17 witness is `>+<@+@@+--#<#>+++`. At lengths 18 and 19 the corresponding words are `>+<@+<+@@+--#<#>++` and `>+<@+<+@@+--#<#>+++`.

Let $G_m(x)=1+m+\dots+m^{x-1}$, with $G_m(0)=0$. Procedure 1 is `-#<#>` followed by $m$ pluses. A call on $x$ counts down to zero and makes one call on the cell to its left per return. For three nonnegative cells $x,y,z$ listed **from right to left**, with zeros farther left, the resulting values are

$$
mx,\quad y\,m^x,\quad z\,m^{yG_m(x)}.
$$

The prefix `>+<@` reenters main at cell 1. The inner `@` selects procedure 1 at cell 2 and leaves both cells 1 and 2 equal to $m$. In the short version, the inner `@@` sees a zero guard. The outer `@@` then acts on $(m,m+1,1)$, yielding $A=m^{(m+1)G_m(m)}$ at the output cell. For $m=3$ this is $3^{52}$.

In the longer version, `+<+@@` first produces $A$ in the inner main. The scheduled move left puts the outer main on a blank cell. Its own `+<+@@` acts on $(A,1,1)$ and produces $m^{G_m(A)}$. The two seeds are $512$ and $3^{52}$.

[Cascade.lean](../lean/Promo/Cascade.lean) proves the cell transformation for arbitrary finite rows. [Towers.lean](../lean/Promo/Towers.lean) proves the programs above and a family of length $16+m+3r$. Inserting $r$ copies of `<+@` at the end of main adds $r$ exponentiations with base $m$ in each of the two activations. The theorem `Promo.Towers.million_digits` gives $iBB(n)\ge 10^{1000000}$ for every $n\ge18$.

## Kolmogorov complexity

For an integer $z$, $K_i(z)$ is the shortest length of a halting iPromo word that outputs $z$. Every halting length-$n$ iPromo witness for $z$ certifies $K_i(z) \le n$.

### Exact description lengths through output 13

[Promo.Exact](../lean/Promo/Exact.lean) proves $K_i(z)=z$ for $0\le z\le10$, $K_i(11)=10$, and $K_i(12)=K_i(13)=11$. For example, `>++<@>+++++` and the length-11 word for 12 in [kolmogorov.tsv](kolmogorov.tsv) both return 12. The Busy Beaver bounds rule out producing 12 with ten or fewer symbols.

### Certified bounds in Lean

[Kolmogorov.lean](../lean/Promo/Kolmogorov.lean) machine-checks:

- **Uniform upper bound on $0..10{,}000$:** $K_i(z) \le 25$ for every integer $0 \le z \le 10{,}000$ (`ki_le_25_for_all_upto_10000`).
- **General constructive upper bound:** a verified balanced-Horner encoder using procedure 1 $= \text{\texttt{-\#}}\,{+}^b$ and `<>` as a zero-digit separator, certifying $K_i(z) \le \text{bestBalancedLen}(z)$ for every $z \in \mathbb{N}$ (`bestBalancedLen_kiLe`).
- **Busy Beaver duality:** $K_i(z) \le n$ for every row $(n, z)$ of [busy-beaver.tsv](busy-beaver.tsv) (`all_certified_kolmogorov_bounds`).

### Witness table (`0..10,000`)

[kolmogorov.tsv](kolmogorov.tsv) provides an explicit, verified iPromo witness (`integer`, `length`, `witness`) for all 10,001 integers $0 \le z \le 10{,}000$. Every witness has length at most **25** (median **22**, mean **21.52**). Exactly 106 of the listed witnesses use length 25.

| Witness family | Rows in `kolmogorov.tsv` | Mechanism |
| --- | ---: | --- |
| Balanced-Horner (bases 2–10) | 9,056 | Repeated multiply-and-add via `-#` $+^b$ |
| Self-calling Horner | 617 | `>+<@>` applying a Horner body twice |
| `Selector` | 224 | Dual-mode exponential/linear iteration (`<+@->`) |
| `SmallRecords` | 77 | Self-reentering selector counter (`-<@+>#` $+^m$) |
| Unary & 0-proc self-call | 15 | $+^n$ and `>+<@>` $+^k$ |
| `Cascade` & `Towers` | 12 | Multi-cell exponential cascade (`-#<#>` $+^m$) |
