module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt

/-!
# Which partial orders keep the average of matching matrices real-rooted

Statements of the paper with this title (Z. Loevseth, 2026) and all definitions that they need. `Solution.lean` proves them.

**The question.** Number the vertices of a graph `G` from `1` to `n`. This directs every edge from the smaller to the larger
label and gives a skew-symmetric matrix `B` with entries `0, 1, -1`. For one labelling `det (x + i B)` has only real roots,
because `i B` is Hermitian. Now take the mean over all labellings that extend a partial order `P` on the vertices. S. Schubr
(doi:10.5281/zenodo.25635226, Conjecture 7.1) conjectured that this mean has only real roots, for every `G` and `P`.

**The answers proved here.** The conjecture is false, already for two disjoint squares and a chain of four elements. It holds if
at most three elements of `P` are comparable to another one. This is a case of Theorem 2: the order of three marked vertices
may have any law, the edges any real weights, and the mean of `det (diag z + i W)` in `n` variables is a real stable polynomial.

**Not stated here.** Theorem 1(b) of the paper, that for every partial order with at least four elements, none of them free,
there is a graph for which the mean has a nonreal root.
-/

@[expose] public section

open Matrix Finset

namespace Schubr

/-- `B_l`: `1` on an edge `uv` with `l u < l v`, `-1` on an edge with `l v < l u`, `0` off the edges. -/
noncomputable def skew {n : ℕ} (G : SimpleGraph (Fin n)) (l : Equiv.Perm (Fin n)) :
    Matrix (Fin n) (Fin n) ℂ := by
  classical exact fun u v => if G.Adj u v then (if l u < l v then 1 else -1) else 0

/-- The labellings that extend `P`. -/
noncomputable def linearExtensions {n : ℕ} (P : PartialOrder (Fin n)) :
    Finset (Equiv.Perm (Fin n)) := by
  classical exact univ.filter fun l => ∀ u v, P.lt u v → l u < l v

/-- The average of `det (z + i B_l)` over the linear extensions of `P`. -/
noncomputable def average {n : ℕ} (G : SimpleGraph (Fin n)) (P : PartialOrder (Fin n)) (z : ℂ) : ℂ :=
  (∑ l ∈ linearExtensions P, (z • (1 : Matrix (Fin n) (Fin n) ℂ) + Complex.I • skew G l).det)
    / (linearExtensions P).card

/-- `v` is not free: it is comparable to another element. -/
def Marked {n : ℕ} (P : PartialOrder (Fin n)) (v : Fin n) : Prop := ∃ u, P.lt u v ∨ P.lt v u

/-! ### Three marked vertices with any law on their order -/

section marks

variable {V : Type*} [Fintype V]

/-- The labellings of `V` in which the three marks come in the order `m (σ 0), m (σ 1), m (σ 2)`. -/
noncomputable def withOrder (m : Fin 3 ↪ V) (σ : Equiv.Perm (Fin 3)) : Finset (V ≃ Fin (Fintype.card V)) := by
  classical exact univ.filter fun l => l (m (σ 0)) < l (m (σ 1)) ∧ l (m (σ 1)) < l (m (σ 2))

/-- The signed weights `W`: `w u v` if `u` comes before `v`, `-w u v` if it comes after `v`, `0` for `u = v`. -/
def signed (w : V → V → ℝ) (l : V ≃ Fin (Fintype.card V)) : Matrix V V ℂ :=
  fun u v => if l u < l v then (w u v : ℂ) else if l v < l u then -(w u v : ℂ) else 0

/-- The polynomial `F` of Theorem 2: the mean of `det (diag z + i W)` if the order of the marks has the law `π`
and, given the order, the labelling is uniform among those with this order. -/
noncomputable def markedAverage [DecidableEq V] (w : V → V → ℝ) (m : Fin 3 ↪ V) (π : Equiv.Perm (Fin 3) → ℝ)
    (z : V → ℂ) : ℂ :=
  ∑ σ, (π σ : ℂ) * ((∑ l ∈ withOrder m σ, (Matrix.diagonal z + Complex.I • signed w l).det) / (withOrder m σ).card)

end marks

/-! ### The statements -/

/-- **Schubr's Conjecture 7.1 is false.** -/
theorem conjecture_false :
    ¬ ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (P : PartialOrder (Fin n)) (z : ℂ), average G P z = 0 → z.im = 0 := by
  sorry

/-- **Proposition 3(a), the root statement.** `G` is the union of the squares `0123` and `4567`, and the relations of `P` are
those of the chain `0 < 4 < 1 < 5`. The mean has no real root at all. -/
theorem two_squares :
    ∃ (G : SimpleGraph (Fin 8)) (P : PartialOrder (Fin 8)),
      (∀ u v, G.Adj u v ↔ s(u, v) ∈ ({s(0, 1), s(1, 2), s(2, 3), s(3, 0), s(4, 5), s(5, 6), s(6, 7), s(7, 4)} : Set (Sym2 (Fin 8)))) ∧
      (∀ u v, P.lt u v ↔ (u, v) ∈ ({(0, 4), (0, 1), (0, 5), (4, 1), (4, 5), (1, 5)} : Set (Fin 8 × Fin 8))) ∧
      ∀ x : ℝ, average G P x ≠ 0 := by
  sorry

/-- **Theorem 1(a).** If at most three elements of `P` are comparable to another element, then the mean has only real roots,
for every graph `G`. -/
theorem theorem_1a {n : ℕ} (G : SimpleGraph (Fin n)) (P : PartialOrder (Fin n))
    (h : ∃ T : Finset (Fin n), T.card ≤ 3 ∧ ∀ v, Marked P v → v ∈ T) (z : ℂ) (hz : average G P z = 0) : z.im = 0 := by
  sorry

/-- **Theorem 2.** For real symmetric weights `w` and any law `π` on the six orders of the marks, `F` has no zero with all
variables in the open upper half-plane. -/
theorem theorem_2 {V : Type*} [Fintype V] [DecidableEq V] (w : V → V → ℝ) (hw : ∀ u v, w u v = w v u) (m : Fin 3 ↪ V)
    (π : Equiv.Perm (Fin 3) → ℝ) (hπ : ∀ σ, 0 ≤ π σ) (hs : ∑ σ, π σ = 1) (z : V → ℂ) (hz : ∀ v, 0 < (z v).im) :
    markedAverage w m π z ≠ 0 := by
  sorry

/-- **Theorem 2, real coefficients.** `F` is real at real points. -/
theorem theorem_2_real {V : Type*} [Fintype V] [DecidableEq V] (w : V → V → ℝ) (hw : ∀ u v, w u v = w v u) (m : Fin 3 ↪ V)
    (π : Equiv.Perm (Fin 3) → ℝ) (x : V → ℝ) : (markedAverage w m π fun v => (x v : ℂ)).im = 0 := by
  sorry

/-- **Theorem 2, last sentence.** `F (x - d_v)` has only real zeros in `x`, for all real `d_v`. -/
theorem theorem_2_roots {V : Type*} [Fintype V] [DecidableEq V] (w : V → V → ℝ) (hw : ∀ u v, w u v = w v u) (m : Fin 3 ↪ V)
    (π : Equiv.Perm (Fin 3) → ℝ) (hπ : ∀ σ, 0 ≤ π σ) (hs : ∑ σ, π σ = 1) (d : V → ℝ) (x : ℂ)
    (hx : markedAverage w m π (fun v => x - d v) = 0) : x.im = 0 := by
  sorry

end Schubr
