# Promo v1

Promo v1 assigns a meaning to every finite word over `+-<>#@`. This document defines how to read a word, how to execute it one step at a time, and which steps the fast evaluator can combine. The result of a halting program is the integer under its final head position.

## Reading a program

1. Discard every character outside the six-symbol alphabet. This applies to whitespace and prose alike. A `+` in a comment still counts.
2. If the first two retained characters are `><`, select xPromo mode. Otherwise select iPromo. The mode marker remains in the program as two head moves.
3. Split the word at every `+-`. The resulting bodies are procedures 0, 1, 2, and so on, including empty bodies. The empty word has one empty body. The word `+-+-` has three.
4. Scan each body from left to right. Each `+`, `-`, `<`, and `>` is one instruction. At a `#`, consume the longest following run of `#` and `@`, including that first `#`. Interpret the token in binary with `#` = 1 and `@` = 0 to obtain a static procedure number. At an `@`, consume consecutive `@` characters only. Their count is the dynamic call offset.

For example, `@#@` is a dynamic call of offset 1 followed by a static call to procedure 2. The source `# #@` becomes `##@`, one call to procedure 6. Use `#<>#@` for two calls separated by a pair of head moves.

Each decoding pass consumes a finite word, and each token rule consumes at least one character. The first character uniquely determines the rule. An arbitrarily large target is a valid instruction.

## Running a program

The tape maps integer addresses to integer values. Initially the head is at address 0 and every cell is zero. In xPromo the integer input replaces the value at address 0. iPromo takes no input. Execution begins unconditionally with the instructions of procedure 0 pending in source order.

Each step takes the next pending instruction. A call puts its callee’s body ahead of the caller’s remaining instructions. All procedures share the tape and head.

| Instruction | State change |
| --- | --- |
| `+` or `-` | Add 1 or subtract 1 at the head. |
| `>` or `<` | Move the head right or left by one cell. |
| Static call to k | If the current cell is nonzero and k exists, enter procedure k. Otherwise continue. |
| Dynamic call of offset n | Read k at the **original** head, move right by n, and schedule a move left by n. If the **new** cell is nonzero and k exists, enter procedure k before the scheduled move. |
| Scheduled move | Move left by n from the head position at the time this instruction executes. This takes one step, including after a skipped dynamic call. |

Procedure 0 is a valid dynamic target. Any negative or out-of-range target is absent. Finishing a body consumes no step. An empty pending sequence halts and yields the current cell. Every nonempty pending sequence has exactly one successor under the table. An infinite sequence of transitions diverges. Every finite execution touches finitely many cells, so an evaluator can represent the tape by its nonzero entries.

In `+>++<@+->+++`, the target at cell 0 is 1 and the guard at cell 1 is 2. The callee moves to cell 2 and writes 3. Its scheduled move returns to cell 1 and the program outputs **2**. In `+<@`, the selector at cell −1 stays zero. Each invocation increments cell 0, so the dynamic guard stays positive and procedure 0 enters itself forever.

**Program size.** Count retained characters, including the mode marker and separators. There are 6ⁿ length-n words across both modes. iBB(n) is the greatest output among halting iPromo words of exactly n characters. Kᵢ(z) is the shortest iPromo length producing z. The empty word witnesses iBB(0) = Kᵢ(0) = 0.

## Using the Python compiler

Run `python3 promo.py [file]` with Python 3.10 or later. Omit the file to read source from standard input. Supply an integer with `--input` (default 0). The optimizing evaluator uses arbitrary-precision integers, a sparse tape, and explicit stacks.

| Outcome | CLI behavior |
| --- | --- |
| Halted | Print the integer on stdout and exit 0. |
| Budget exhausted with work pending | Print `pending` on stderr and exit 1. |
| Divergence proved by a fast rule | Print `diverges` on stderr and exit 2. |

`--limit N` bounds evaluator steps and `--stats` prints their count. Each dispatch executes one optimized instruction and can perform a scan or a large-integer operation. A pending result establishes only that the budget ran out.

For Python callers, pass `decode(source)` to `evaluate` in [promo.py](promo.py). A halting result exposes the output, final head and full sparse tape. The [universality proof](UNIVERSALITY.md) uses the abstract machine rules above.

## Invariants behind fast execution

### Straight-line code and calls

Between calls, the head follows a fixed path and every write adds a constant. One block therefore stores an exit displacement and a map of offsets to net increments relative to the entry head. Apply the increments, then move the head. Opposite increments cancel even when they are separated by head movement. A static call to a missing or empty body can be removed before folding blocks. A skipped dynamic call has a right move and matching left move with no intervening writes, so fast mode can skip the pair.

The Kotlin compiler already combines adds and moves, drops missing calls, and inlines some guarded static calls. Its call-graph analysis treats unresolved dynamic targets conservatively. The v1 evaluator keeps procedure numbers stable and uses runtime lookup for dynamic calls. Its folding works on decoded instructions so removing a call cannot merge two source tokens.

### Counting recursive activations

Consider a body beginning with a straight-line prefix P, followed by a static self-call and a suffix S. Each activation executes P once. When the self-call first sees a zero guard, pending work consists of one copy of S **per activation**, including the last. This is the invariant behind the Kotlin compiler’s while/for conversion and its product updates.

If P returns the head to its starting cell, let g be that cell on entry and d its net increment in P. The guard after k prefixes is g + kd. Take the first **positive** integer k for which it vanishes. For nonzero d, check that −g is divisible by d and the quotient is positive. For d = 0, a zero guard gives k = 1 and any other guard proves divergence. No suffix can affect this decision because it runs only after descent stops.

Apply all prefix increments multiplied by k. A stationary additive suffix can likewise multiply its increments by k. A suffix consisting only of moves displaces the head by k times its stride. A suffix that both moves and writes must translate its writes on each return. A suffix with other calls is replayed in order unless the scalar rule below applies.

For instance, `><#+---#++` with input 6 executes procedure 1’s prefix `--` three times and its suffix `++` three times, yielding 6. Input 3 makes the guards 1, −1, −3, … and proves divergence. A zero input skips the call from procedure 0 entirely.

### Three additional shortcuts

1. **Scan on a moving head.** If P moves by a nonzero stride s and has no net writes, the successive guards are the original cells at h + s, h + 2s, and so on. Scan this progression to its first absent entry in the sparse tape. Finite support guarantees termination of the scan. Then jump to that address and apply the suffix the same number of times. In `+>+>+<<#+->#>`, the guard cells at 1 and 2 are occupied, cell 3 is empty, and three return moves leave the head at 6. A moving prefix with writes uses ordinary execution.
2. **Compose scalar arithmetic on unwind.** A procedure of the form “subtract one, call self, add m” implements a guarded multiplication by m on nonnegative inputs when m ≥ 0. Positive input x gives x returns, and a zero argument skips the call. A suffix made of these calls and nonnegative scalar additions has the form F(x) = ax + b and preserves this domain. After k returns, Fᵏ(x) = aᵏx + b(1 + a + … + aᵏ⁻¹). Fast mode computes this with integer exponentiation, with separate cases for a = 0 and a = 1. Other calls, writes to neighboring cells or unproved signs fall back to execution. Output size still determines the memory needed to materialize a result.
3. **Prove dynamic reentry.** Suppose a procedure starts with a block that moves left by exactly the offset of its next dynamic call. If the block preserves the selector, the selector names this procedure, and the guard is nonzero, each recursive entry starts at the same head. Only the block’s fixed increment d at that head can change the next guard. If the current guard and its subsequent progression can never hit zero, every invocation enters another before returning. This proves divergence for `+<@` in two fast dispatches. With input −3, `><+<@` eventually reaches a zero guard and executes all three scheduled return moves.

### A checked Busy Beaver witness

The [reported length-21 witness](bounds/README.md) is `++#+#+#+--#+#@+--#@++`. Procedure 2 doubles a nonnegative argument. On a positive argument x, procedure 1 descends to zero and then repeats “add one, call procedure 2” x times. Each return maps y to 2y + 2, producing 2^(x+1) − 2 from zero. Main calls procedure 1 with arguments 2, 7 and 255, producing 6, 254 and finally **2²⁵⁶ − 2**. Fast mode takes nine dispatches. This certifies iBB(21) ≥ 2²⁵⁶ − 2.

## Conformance checks

Run `python3 -m unittest -v`. Tests cover decoding, signed arithmetic, step budgets, recursion shortcuts, dynamic returns, the 21-character witness, and the register-machine translation. During validation, the optimizing compiler was also checked against an independent small-step evaluator on all 9,331 words through length five.
