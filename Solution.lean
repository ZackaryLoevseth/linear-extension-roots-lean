module

public import Schubr

/-! The proofs of the statements in `Challenge.lean`. The statements are the same, the proofs come from the library `Schubr`. -/

@[expose] public section

open Matrix Finset

namespace Schubr

/-- **Schubr's Conjecture 7.1 is false.** -/
theorem conjecture_false :
    ¬ ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (P : PartialOrder (Fin n)) (z : ℂ), average G P z = 0 → z.im = 0 :=
  not_conjecture

/-- **Proposition 3(a), the root statement.** `G` is the union of the squares `0123` and `4567`, and the relations of `P` are
those of the chain `0 < 4 < 1 < 5`. The mean has no real root at all. -/
theorem two_squares :
    ∃ (G : SimpleGraph (Fin 8)) (P : PartialOrder (Fin 8)),
      (∀ u v, G.Adj u v ↔ s(u, v) ∈ ({s(0, 1), s(1, 2), s(2, 3), s(3, 0), s(4, 5), s(5, 6), s(6, 7), s(7, 4)} : Set (Sym2 (Fin 8)))) ∧
      (∀ u v, P.lt u v ↔ (u, v) ∈ ({(0, 4), (0, 1), (0, 5), (4, 1), (4, 5), (1, 5)} : Set (Fin 8 × Fin 8))) ∧
      ∀ x : ℝ, average G P x ≠ 0 := by
  refine ⟨G8, P8, ?_, ?_, no_real_zero⟩
  · intro u v
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    change adj u v = true ↔ _
    revert u v; decide
  · intro u v
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    change (0 < rk u ∧ rk u < rk v) ↔ _
    revert u v; decide

/-- **Theorem 1(a).** If at most three elements of `P` are comparable to another element, then the mean has only real roots,
for every graph `G`. -/
theorem theorem_1a {n : ℕ} (G : SimpleGraph (Fin n)) (P : PartialOrder (Fin n))
    (h : ∃ T : Finset (Fin n), T.card ≤ 3 ∧ ∀ v, Marked P v → v ∈ T) (z : ℂ) (hz : average G P z = 0) : z.im = 0 :=
  at_most_three G P h z hz

/-- **Theorem 2.** For real symmetric weights `w` and any law `π` on the six orders of the marks, `F` has no zero with all
variables in the open upper half-plane. -/
theorem theorem_2 {V : Type*} [Fintype V] [DecidableEq V] (w : V → V → ℝ) (hw : ∀ u v, w u v = w v u) (m : Fin 3 ↪ V)
    (π : Equiv.Perm (Fin 3) → ℝ) (hπ : ∀ σ, 0 ≤ π σ) (hs : ∑ σ, π σ = 1) (z : V → ℂ) (hz : ∀ v, 0 < (z v).im) :
    markedAverage w m π z ≠ 0 :=
  marked_stable hw m hπ hs hz

/-- **Theorem 2, real coefficients.** `F` is real at real points. -/
theorem theorem_2_real {V : Type*} [Fintype V] [DecidableEq V] (w : V → V → ℝ) (hw : ∀ u v, w u v = w v u) (m : Fin 3 ↪ V)
    (π : Equiv.Perm (Fin 3) → ℝ) (x : V → ℝ) : (markedAverage w m π fun v => (x v : ℂ)).im = 0 :=
  marked_real hw m π x

/-- **Theorem 2, last sentence.** `F (x - d_v)` has only real zeros in `x`, for all real `d_v`. -/
theorem theorem_2_roots {V : Type*} [Fintype V] [DecidableEq V] (w : V → V → ℝ) (hw : ∀ u v, w u v = w v u) (m : Fin 3 ↪ V)
    (π : Equiv.Perm (Fin 3) → ℝ) (hπ : ∀ σ, 0 ≤ π σ) (hs : ∑ σ, π σ = 1) (d : V → ℝ) (x : ℂ)
    (hx : markedAverage w m π (fun v => x - d v) = 0) : x.im = 0 :=
  marked_shift hw m hπ hs d hx

end Schubr
