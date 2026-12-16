# Promo v1 is Turing complete

**Promo construction and proof by qualiascript.** For every partial computable function f from ℤ to ℤ, there is an xPromo word that returns f(x) on each input in its domain and runs forever on every other input. Conversely, every xPromo word computes a partial computable function. The construction uses only the [v1 transition rules](PROMO.md#running-a-program).

## The source machine

Use the register machine of Shepherdson and Sturgis. Theorem 10.3 gives a program for every unary partial computable function on ℕ with three natural-number registers, the input initially in R₁, all other registers zero, and the result finally in R₁. Its instructions increment, decrement under the positive-register precondition, and branch on a zero test. We name both successors of a test explicitly. A nonzero test expresses a zero test by exchanging its successors. A fall-through is the label of the next line. We also allow an unconditional jump and a halt destination H. Each of these conventions admits an effective relabelling of the source program. [Shepherdson and Sturgis, *Computability of Recursive Functions* (1963), §§2, 4 and Theorem 10.3](https://www.cs.cmu.edu/~15455/resources/ShepherdsonSturgis1963.pdf#page=23)

The source instruction forms are INC(r, j), DEC(r, j), JUMP(j), and JNZ(r, y, z). JNZ chooses y for a nonzero Rᵣ and z for zero. A source program is a finite table of instructions with a designated entry. Reaching H ends the run.

## Emitting a six-symbol word

Place the program counter at address −2, a constant 1 at −1, and Rᵣ at address r−1. Procedure 0 initializes the machine. Procedure 1 dispatches instructions. Give the m instruction labels distinct consecutive procedure numbers 2 through m+1, written p(i). Set p(H) = 0. Each JNZ gets a separate helper numbered after those m procedures.

Write U(d) for d plus signs when d ≥ 0 and |d| minus signs otherwise. Write B(k) for the binary digits of a positive procedure number with 1 replaced by `#` and 0 by `@`. Powers of movement symbols below mean repetition. Juxtaposition means literal concatenation.

- **Procedure 0** emits `><`, then `<+<`, U(p(entry)), and `#>>`. The mode marker preserves the input at address 0. The next moves set the guard to 1 and place the head on the program counter. The static call `#` starts the dispatcher when the counter is nonzero. The two final moves recover R₁ after dispatch ends.
- **Procedure 1** is exactly `@#`. The decoder reads two tokens. From −2, `@` selects the instruction numbered by the program counter, moves to the guard at −1, enters that procedure, and schedules one move left on return. The trailing `#` calls procedure 1 again if the new program counter is nonzero.
- **An instruction procedure** starts and finishes at −1. Define Set(i,j) to emit `<` U(p(j)−p(i)) `>`. From the guard it changes a counter currently holding p(i) to p(j) and returns to the guard.

| Instruction at i | Body emitted |
| --- | --- |
| INC(r, j) | `>`ʳ `+` `<`ʳ Set(i,j) |
| DEC(r, j) | `>`ʳ `-` `<`ʳ Set(i,j) |
| JUMP(j) | Set(i,j) |
| JNZ(r, y, z) with helper h | Set(i,z) `>`ʳ B(h) `<`ʳ |
| Helper h for this JNZ | `<`ʳ⁺¹ U(p(y)−p(z)) `>`ʳ⁺¹ |

JNZ first installs the zero successor. The head then reaches Rᵣ, and B(h) executes exactly when that register is nonzero. From Rᵣ, r+1 left moves reach −2. The helper adds the difference between the two successor numbers and returns to Rᵣ. The test preserves every register, including the one it reads. It also works when either successor is H or both are the same.

Join bodies in procedure-number order with `+-`. Inside a body, each run of arithmetic at one location has a single sign and is bounded by movement or a call. The static helper call is bounded by moves. The dispatcher’s leading `@` consumes only itself. Thus no body acquires an unintended separator or merged call. Every exponent and procedure number in the construction is obtained from the finite source table, so this is a computable translation. [Executable translation](register_translation.py)

**Example.** A machine whose only instruction increments R₁ and halts compiles to the following complete word. On input 7, procedure 2 increments cell 0, changes the program counter from 2 to 0, and returns at −1. The scheduled left move reaches the zero counter. Procedure 0 then finishes at cell 0 with output 8.

```text
><<+<++#>>+-@#+->+<<-->
```

## Simulation lemma

At the beginning of a dispatcher activation for source label i, the head is at −2, the counter equals p(i), the guard equals 1, and each cell r−1 equals Rᵣ. Outside the dispatcher, the only pending work is the final pair of moves in procedure 0. Each recursive dispatcher call is in tail position.

Initialization establishes the invariant. Assuming it at i, the dynamic call enters exactly procedure p(i) at −1. The four instruction cases above make exactly the specified register update and install exactly the selected successor. Each has a finite body and invokes at most one finite, nonrecursive helper. The body returns at −1, so the dynamic return move reaches −2 in every case. A live successor reestablishes the invariant at the next dispatcher activation. A halt successor suppresses the tail call, and procedure 0 finishes at R₁. An entry of H gives that same output immediately.

Induction therefore simulates each finite source prefix. A halting source run yields exactly its output. An infinite source run produces infinitely many dispatcher activations, each taking a positive finite number of Promo steps, so the target diverges. This proves universality for natural inputs and outputs. In particular one can choose the source that interprets an encoded machine/input pair, giving a single universal xPromo word.

## Native signed input and output

Use the bijection e from ℤ to ℕ that enumerates **0, +1, −1, +2, −2, …**. Thus e(0) = 0, e(k) = 2k−1 and e(−k) = 2k for k > 0. Given f, the natural function g = e ∘ f ∘ e⁻¹ is partial computable. Apply the source theorem to g. The following two finite instruction routines adapt that machine to Promo’s native integer interface. Their INC, DEC and JNZ act on signed Promo cells by the very same emission rules. Only these adapters require signed arithmetic. [Executable adapters in translate_signed](register_translation.py)

**Input.** Keep the residual in R₁, initially x. Reserve two fresh zero registers I and T. Initially I = 0 and the candidate is 0. At a candidate, stop searching when the residual is zero. Otherwise increment I and move the residual by I units, subtracting on odd rounds and adding on even rounds. The two alternating code paths record parity. To repeat exactly I times, transfer I units to T, adjusting the residual once per unit, then transfer them all back.

After round i the candidate is e⁻¹(i) and the residual is x−e⁻¹(i). Indeed the candidate changes by +1, −2, +3, −4, …, the opposite of the change to the residual. Every x is reached after exactly e(x) rounds. At the match, transfer I into the zero R₁. This leaves e(x) in R₁, both scratch registers zero, and all other source registers at their initial values. Zero input goes straight to the core.

**Output.** On a halting core run, R₁ contains n = g(e(x)). Subtract pairs of units until zero, counting complete pairs in I. For n = 2k, the result is formed by subtracting k units from zero. For n = 2k+1, consuming the unpaired unit leaves zero, and the routine adds one and then k more. Both paths finish at e⁻¹(n). The scratch registers are outside the core’s address range. Both adapters terminate on their stated domains. If the core diverges, the output routine is never reached. This gives the claimed partial function on native signed integers.

## Converse

A Turing machine can store the finite program, a signed head coordinate, the finitely many nonzero tape entries, and the finite sequence of pending instructions at each finite time. It can decode a word and compute each v1 transition using integer arithmetic and finite searches. It returns the final cell when the pending sequence empties. Otherwise it keeps simulating. Thus Promo computes exactly the partial computable integer functions. ∎
