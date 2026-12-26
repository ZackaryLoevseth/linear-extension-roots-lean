# Lean proofs for "Which partial orders keep the average of matching matrices real-rooted"

Lean 4 with Mathlib (both v4.37.0-rc1). No `sorry`, no extra hypothesis. The only axioms are Lean's three standard ones (`propext`, `Classical.choice`, `Quot.sound`).

## What is proved

For a graph G and a partial order P on the same n vertices, `average G P z` is the average of det(z + iB_λ) over the linear extensions λ of P (`Schubr/Defs.lean`).

| Paper | Statement | In Lean (`Schubr.`) |
|---|---|---|
| Conjecture 7.1 of Schubr is false | It isn't true that every zero of every average is real | `not_conjecture` |
| Proposition 3(a), the root statement | The average for two squares and the chain 0 < 4 < 1 < 5 has no real zero | `no_real_zero` |
| Theorem 1(a) | If at most three elements of P are comparable to another one, all zeros of the average are real, for every graph | `at_most_three` |
| Theorem 2 | For any law on the six orders of three marks and any real symmetric weights, the averaged polynomial in n variables is stable | `E_stable` |
| Brändén's criterion, the direction used | Nonnegative Rayleigh differences give a stable polynomial or zero | `stable_or_zero` |

## What is not covered

- Theorem 1(b): for every partial order with four or more elements, none free, there is a bad graph. Lean has only the one example above. The written proof in the paper was checked line by line by GPT.
- The formula of the polynomial in Proposition 3(a), the seven-vertex example 3(b) and the exhaustive count 3(c). These are exact computations in the folder `anc` of the paper.

## Do the Lean statements say what the paper says?

`Schubr/Agree.lean` starts with definitions and statements that another model (OpenAI's GPT) wrote from the text of the results alone, without seeing these files. Below them it is proved that they follow from the theorems here (`Outside.theorem_1`, `Outside.theorem_2`). Only the import line of that text was changed.

`E_stable` sums over all labellings, each with the weight of the order of its marks. This is n!/6 times the polynomial F of the paper. `evC_cf` says that its terms are the determinants of diag(z) + iW. This reading was made only by Claude, which also wrote the proofs.

## Where the proof is

| File | Content |
|---|---|
| `Defs`, `Det`, `Kernel`, `Count`, `Main` | The counterexample. The 40,320 labellings are counted by Lean's kernel |
| `Multiaffine` | Multiaffine polynomials, Rayleigh differences, Brändén's criterion |
| `Ineq`, `Law` | The inequality for three points on a grid, first for one order, then for any law |
| `Minor`, `Position` | Principal minors of iW, rotation and reflection, independent positions |
| `Marks`, `Propagate`, `Stab` | The pairs of marks, all pairs by Cayley's hyperdeterminant, stability on the grid |
| `Limit`, `Positive` | The grid size goes to infinity. Theorems 2 and 1(a) |
| `Agree` | Comparison with the second translation |

## How it was checked

- All files compiled from an empty output folder: `logs/build.log`.
- `#print axioms`: `logs/axioms.txt`. GitHub repeats the build and this comparison on every push.
- A second checker, [nanoda](https://github.com/ammkrn/nanoda_lib) (Rust, separate from Lean's kernel), accepted all 27,179 declarations: `logs/nanoda.log`. As a control, it refused a copy in which one statement had been swapped: `logs/nanoda-control-refused.log`.

## Build

Lean 4.37.0-rc1 and Mathlib v4.37.0-rc1 (`lean-toolchain`, `lake-manifest.json`):

```
lake exe cache get
lake build
```

## Credit

The conjecture is by S. Schubr (doi:10.5281/zenodo.25635226). The paper has the references, and says who found what and how AI models were used. The proofs in Lean were written by Anthropic's Claude, the text in `Schubr/Agree.lean` above the comparison by OpenAI's GPT.

## Licence

Apache 2.0, see [LICENSE](LICENSE).
