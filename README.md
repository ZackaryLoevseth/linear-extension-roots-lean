# Lean proofs for "Which partial orders keep the average of matching matrices real-rooted"

Lean 4 with Mathlib (both v4.37.0-rc1), for the paper [hexagon:2612.08285](https://hexagonmath.org/2612.08285). No `sorry`, no extra hypothesis. The only axioms are Lean's three standard ones (`propext`, `Classical.choice`, `Quot.sound`).

## What is proved

`Challenge.lean` has all definitions and the six statements, about 110 lines, readable without the rest. `Solution.lean` proves them. `Challenge.lean` contains `sorry` in place of the proofs on purpose; Lean's own tool `lake comparator` checks that `Solution.lean` proves exactly these statements with exactly these definitions.

| Paper | Statement | In Lean (`Schubr.`) |
|---|---|---|
| Conjecture 7.1 of Schubr is false | It isn't true that every zero of every average is real | `conjecture_false` |
| Proposition 3(a), the root statement | The average for two squares and the chain 0 < 4 < 1 < 5 has no real zero | `two_squares` |
| Theorem 1(a) | If at most three elements of P are comparable to another one, all zeros of the average are real, for every graph | `theorem_1a` |
| Theorem 2 | For any law on the order of three marks and any real symmetric weights, F is real stable, and F(x − d_v) has only real zeros in x | `theorem_2`, `theorem_2_real`, `theorem_2_roots` |

The library also proves Brändén's criterion in the direction that is used, `stable_or_zero`: nonnegative Rayleigh differences give a stable polynomial or zero.

## What is not covered

- Theorem 1(b): for every partial order with four or more elements, none free, there is a bad graph. Lean has only the one example above. The written proof in the paper was checked line by line by GPT.
- The formula of the polynomial in Proposition 3(a), the seven-vertex example 3(b) and the exhaustive count 3(c). These are exact computations in the folder `anc` of the paper.

## Do the Lean statements say what the paper says?

`Schubr/Agree.lean` starts with definitions and statements that another model (OpenAI's GPT) wrote from the text of the results alone, without seeing these files. Below them it is proved that they follow from the theorems here (`Outside.theorem_1`, `Outside.theorem_2`). Only the import line of that text was changed.

Theorem 2 is stated as in the paper: `markedAverage` draws the order of the marks from a law π and then takes the mean over all labellings with this order.

## Where the proof is

| File | Content |
|---|---|
| `Defs` | All definitions of the statements |
| `Det`, `Kernel`, `Count`, `Main` | The counterexample. The 40,320 labellings are counted by Lean's kernel |
| `Multiaffine` | Multiaffine polynomials, Rayleigh differences, Brändén's criterion |
| `Ineq`, `Law` | The inequality for three points on a grid, first for one order, then for any law |
| `Minor`, `Position` | Principal minors of iW, rotation and reflection, independent positions |
| `Marks`, `Propagate`, `Stab` | The pairs of marks, all pairs by Cayley's hyperdeterminant, stability on the grid |
| `Limit`, `Positive` | The grid size goes to infinity. Theorem 2 for sums over labellings, Theorem 1(a) |
| `Paper` | Theorem 2 in the form of the paper |
| `Agree` | Comparison with the second translation |

## How it was checked

- All files compiled from an empty output folder: `logs/build.log`.
- `lake comparator`, run once more outside GitHub: `logs/comparator.log`. Five altered copies of `Challenge.lean` (two changed definitions, three changed statements) were all refused: `logs/comparator-controls.log`.
- `#print axioms`: `logs/axioms.txt`. GitHub repeats the build and this comparison on every push.
- GitHub also runs `lake comparator` on every push, with Lean's kernel and two independent checkers, nanoda and con-ron.
- For the first version of these files, a separate build of [nanoda](https://github.com/ammkrn/nanoda_lib) (Rust, separate from Lean's kernel), accepted all 27,179 declarations: `logs/nanoda.log`. As a control, it refused a copy in which one statement had been swapped: `logs/nanoda-control-refused.log`.

## Build

Lean 4.37.0-rc1 and Mathlib v4.37.0-rc1 (`lean-toolchain`, `lake-manifest.json`):

```
lake exe cache get
lake build
```

## Related Lean projects

- [the-omega-institute/trureturing, pull request 46298](https://github.com/the-omega-institute/trureturing/pull/46298) proves the case without a partial order, the conjecture of Mira-Albanés.
- [PerAlexandersson/RealRooted](https://github.com/PerAlexandersson/RealRooted) is a library on real-rooted and stable polynomials and has Brändén's criterion in both directions.

No code was taken from either. Both were found after the proofs here were finished.

## Credit

The conjecture is by S. Schubr (doi:10.5281/zenodo.25635226). The paper has the references, and says who found what and how AI models were used. The proofs in Lean were written by Anthropic's Claude, the text in `Schubr/Agree.lean` above the comparison by OpenAI's GPT.

## Licence

Apache 2.0, see [LICENSE](LICENSE). `scripts/verify-comparator.sh` comes from the [Palomar template](https://github.com/PalomarRegistry/PalomarTemplate) (Apache 2.0).
