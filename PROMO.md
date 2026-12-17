# Promo v1 Specification

Promo v1 assigns a well-defined meaning to every finite word over the six-symbol alphabet `+-<>#@`. This document specifies how source text is decoded, how the small-step abstract machine executes it, and which algebraic shortcuts the optimizing evaluator in [promo.py](promo.py) applies. A halting program outputs the integer under its final head position.

## Decoding a program

1. **Filter the alphabet.** Discard every character outside `+-<>#@`, including whitespace and prose. Any symbol from `+-<>#@` inside a comment still counts as code.
2. **Select the mode.** If the first two retained characters are `><`, select **xPromo** (input-taking) mode; otherwise select **iPromo** (input-free) mode. The leading `><` stays in procedure 0 as two head moves.
3. **Split procedures.** Split the retained word at every `+-`. The resulting segments are procedures `0, 1, 2, …`, including empty ones: the empty word yields one empty procedure, and `+-+-` yields three.
4. **Tokenize each body left to right.**
   - Each `+`, `-`, `<`, and `>` is a single instruction.
   - At `#`, consume the longest contiguous run of `#` and `@` starting with that `#`. Read the run in binary (`#` = 1, `@` = 0) to obtain a static procedure number *k* ≥ 1.
   - At `@`, consume consecutive `@` characters only. Their count *n* ≥ 1 is the dynamic call offset.

For example, `@#@` decodes as a dynamic call of offset 1 followed by a static call to procedure 2. Because non-alphabet characters are stripped before tokenization, `# #@` becomes `##@` (a single static call to procedure 6); write `#<>#@` to separate two consecutive calls with a canceling pair of moves.

Every decoding pass is deterministic and consumes at least one character per token, with the leading character uniquely selecting the rule. Arbitrarily large procedure targets are syntactically valid.

## Operational semantics

The tape maps integer addresses to integer values. Initially the head is at address 0 and every cell holds 0. In xPromo mode, the integer input is written to address 0; iPromo takes no input. Execution begins unconditionally with the instructions of procedure 0 pending in source order.

Each step pops and executes the next pending instruction. Entering a procedure prepends its body ahead of the caller's remaining instructions. All procedures share the same tape and head.

| Instruction | Transition |
| --- | --- |
| `+` or `-` | Add 1 or subtract 1 at the current head position. |
| `>` or `<` | Move the head right (+1) or left (−1) by one cell. |
| Static call to *k* | If the current cell is nonzero and procedure *k* exists, prepend body *k* to pending work; otherwise do nothing. |
| Dynamic call of offset *n* | Read *k* from the **original** head cell, move right by *n*, and schedule a return move left by *n*. If the **new** cell is nonzero and procedure *k* exists, prepend body *k* ahead of the scheduled move. |
| Scheduled move of offset *n* | Move left by *n* from the head position when this instruction runs. Always consumes one step, even after a skipped dynamic call. |

Procedure 0 is a valid dynamic target; negative or out-of-range targets are treated as absent. Finishing a procedure body consumes no step. When the pending sequence becomes empty, the machine halts and returns the integer at the head. Every nonempty pending sequence has a unique successor; an infinite transition sequence diverges. Because every finite run visits finitely many cells, an evaluator may represent the tape sparsely by its nonzero entries.

**Examples.**
- In `+>++<@+->+++`, procedure 0 writes 1 at cell 0 and 2 at cell 1, returns to cell 0, and executes `@`. It reads target `1` at cell 0, moves to guard cell 1 (nonzero), enters procedure 1 (`>+++`, writing 3 at cell 2), and then executes the scheduled left move back to cell 1, halting with output **2**.
- In `+<@`, the selector at cell −1 stays 0 while each invocation increments cell 0; the guard remains positive, so procedure 0 calls itself forever and diverges.

**Program size.** Length counts all retained symbols, including the `><` mode marker and `+-` separators, giving 6ⁿ words of length *n* across both modes. **iBB(*n*)** is the maximum output among halting iPromo words of exact length *n*, and **Kᵢ(*z*)** is the minimum length of an iPromo word halting with output *z*. The empty word witnesses `iBB(0) = Kᵢ(0) = 0`.

## Using the Python evaluator

Run `python3 promo.py [file]` with Python 3.10 or later (omit `file` to read from standard input). Pass `--input N` for xPromo input (default `0`). The evaluator uses arbitrary-precision integers, a sparse tape, and explicit stacks.

| Outcome | CLI behavior |
| --- | --- |
| Halted | Prints the output integer to stdout and exits with status `0`. |
| Step budget exhausted | Prints `pending` to stderr and exits with status `1`. |
| Divergence proved by a shortcut rule | Prints `diverges` to stderr and exits with status `2`. |

`--limit N` caps the number of optimized evaluator dispatches, and `--stats` prints that dispatch count to stderr. Each dispatch executes one optimized instruction (which may collapse a straight-line block, scan a tape progression, or evaluate a closed-form affine loop). A `pending` result indicates only that the budget was reached.

From Python, pass `decode(source)` to `evaluate` in [promo.py](promo.py); a halting `Result` exposes `output`, `head`, `steps`, and the sparse `tape`. The [universality proof](UNIVERSALITY.md) and the [Lean 4 formalization](lean/) are stated directly over the small-step semantics above.

## Fast-evaluator optimizations

### Straight-line blocks and calls

Between calls, the head follows a fixed path and every write adds a constant. The compiler in [promo.py](promo.py) folds each straight-line run into a single block storing an exit displacement and a map from relative offsets to net increments; execution applies the increments and then shifts the head. Opposite increments cancel even across intermediate head moves. Static calls to missing or empty procedures are dropped prior to block folding, and skipped dynamic calls whose right and left moves have no intervening writes are elided at runtime.

Procedure numbers remain fixed throughout compilation, and dynamic targets are resolved at runtime. Folding operates strictly on decoded instruction streams, so removing a dead call never merges adjacent source tokens.

### Collapsing self-recursive activations

Consider a procedure body consisting of a straight-line prefix *P*, a static self-call, and a suffix *S*. Each recursive activation executes *P* once. When the self-call first encounters a zero guard, pending work consists of one copy of *S* **per activation**, including the final one. This invariant underlies both the fast evaluator's loop-collapse rules and the formal shortcut lemmas in [Promo/Shortcuts.lean](lean/Promo/Shortcuts.lean).

If *P* has zero net head displacement, let *g* be the guard cell on entry and *d* its net increment in *P*. After *k* prefixes the guard is *g* + *kd*. The loop exits at the smallest **positive** integer *k* such that *g* + *kd* = 0:
- For *d* ≠ 0, termination requires *d* to divide −*g* with a positive quotient *k* = −*g*/*d*; otherwise the loop diverges.
- For *d* = 0, a zero guard gives *k* = 1, while any nonzero guard proves divergence.

No suffix can alter this exit count because *S* runs only after descent terminates. The evaluator applies *P*'s net increments multiplied by *k*, then handles *S*:
- A stationary additive suffix applies its increments multiplied by *k*.
- A pure-movement suffix displaces the head by *k* times its stride.
- A suffix that both moves and writes translates its writes on each return, and a suffix with nested calls replays in order unless the affine rule below applies.

For example, `><#+---#++` on input 6 executes procedure 1's prefix `--` three times and its suffix `++` three times, halting with 6. On input 3 the guards are 1, −1, −3, …, proving divergence immediately; on input 0 the call in procedure 0 is skipped.

### Three additional shortcuts

1. **Moving-head scans.** When *P* moves by a nonzero stride *s* with no net writes, successive guards lie at *h* + *s*, *h* + 2*s*, …. The evaluator scans this arithmetic progression to its first absent (zero) entry in the sparse tape—guaranteed to exist by finite support—jumps directly there, and applies *S* the same number of times. For example, in `+>+>+<<#+->#>`, cells 1 and 2 are nonzero, cell 3 is zero, and three return moves leave the head at 6. Moving prefixes with writes fall back to step-by-step execution.
2. **Closed-form affine unwind.** A procedure that decrements by 1, recurses, and adds *m* ≥ 0 computes multiplication by *m* on nonnegative inputs (with zero skipping the call). A suffix built from such calls and nonnegative scalar additions acts as *F*(*x*) = *ax* + *b* on nonnegative integers, so *k* unwinds evaluate *F*ᵏ(*x*) = *a*ᵏ*x* + *b*(1 + *a* + … + *a*ᵏ⁻¹) via fast integer exponentiation (handling *a* = 0 and *a* = 1 directly). Other calls, writes to neighboring cells, or unproved signs fall back to standard execution.
3. **Dynamic reentry detection.** When a procedure begins with a straight-line block that moves left by the exact offset of its following dynamic call, preserves the selector cell naming that same procedure, and sees a nonzero guard, every recursive entry begins at the same head. Only the block's fixed increment *d* at that head changes the guard. If the resulting arithmetic progression never hits zero, divergence is proved immediately—for example, `+<@` is proved divergent in two dispatches, whereas `><+<@` on input −3 reaches zero and executes all three scheduled return moves.

### Worked example: affine unwind at length 21

The 21-symbol iPromo word `++#+#+#+--#+#@+--#@++` illustrates the affine unwind rule: procedure 2 doubles a nonnegative argument, and on a positive argument *x*, procedure 1 descends to zero and applies *y* ↦ 2*y* + 2 exactly *x* times, yielding 2ˣ⁺¹ − 2 from zero. Procedure 0 calls procedure 1 on 2, then 6 + 1 = 7, then 254 + 1 = 255, halting with **2²⁵⁶ − 2**. The Python evaluator completes it in 9 dispatches, and [Promo/Bounds.lean](lean/Promo/Bounds.lean) proves its exact output (as well as an 18-symbol word producing the same integer). The [current Busy Beaver records](bounds/README.md) surpass this dramatically—reaching $2^{2^{512}-1}$ at length 18 and towers of twos up to height $2^{126}+132$ at length 22—with symbolic proofs in Lean 4.

## Verification and conformance

- **Python test suite:** `python3 -m unittest -v` tests decoding, signed arithmetic, step budgets, recursion shortcuts, dynamic returns, the length-15, length-16 and length-21 witnesses, small instances of the larger constructions, the `factorial`/`collatz`/`prime` fixtures, and the register-machine translation. The optimizing evaluator was also cross-checked against an independent small-step evaluator on all 9,331 words of length at most 5.
- **Lean 4 formalization:** [lean/](lean/) formalizes the exact small-step semantics, proves `runSmallStep_sound` for the executable `promo-lean` evaluator, and machine-checks the Busy Beaver bounds, Kolmogorov bounds, sample fixture evaluations, and Turing completeness.
