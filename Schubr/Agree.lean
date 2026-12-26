import Schubr.Main
import Schubr.Positive

namespace Outside

noncomputable section

open scoped Classical

-- A labelling is a bijection from V = {0, ..., n-1} to {0, ..., n-1}.
abbrev Labelling (n : ℕ) := Equiv.Perm (Fin n)

-- A linear extension sends u < v in P to l(u) < l(v) in the usual label order.
def IsLinearExtension {n : ℕ} (P : PartialOrder (Fin n)) (l : Labelling n) : Prop :=
  ∀ u v : Fin n, P.lt u v → (l u).val < (l v).val

-- The sum runs over all linear extensions of P, each counted once.
def linearExtensions {n : ℕ} (P : PartialOrder (Fin n)) : Finset (Labelling n) :=
  Finset.univ.filter (IsLinearExtension P)

-- B_l has entries 1 on increasing edges, -1 on decreasing edges, and 0 otherwise.
def B {n : ℕ} (G : SimpleGraph (Fin n)) (l : Labelling n) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun u v =>
    if G.Adj u v ∧ (l u).val < (l v).val then 1
    else if G.Adj u v ∧ (l v).val < (l u).val then -1
    else 0

-- The matrix x I + i B_l has x on the diagonal plus the constant entries of i B_l.
def extensionMatrix {n : ℕ} (G : SimpleGraph (Fin n)) (l : Labelling n) :
    Matrix (Fin n) (Fin n) (Polynomial ℂ) :=
  Matrix.of fun u v =>
    (if u = v then Polynomial.X else 0) + Polynomial.C (Complex.I * B G l u v)

-- A_{G,P}(x) is the sum of det(x I + i B_l) divided by e(P) = L.card.
-- Every finite partial order has a linear extension, even when n = 0.
def average {n : ℕ} (G : SimpleGraph (Fin n)) (P : PartialOrder (Fin n)) :
    Polynomial ℂ :=
  let L := linearExtensions P
  Polynomial.C (1 / (L.card : ℂ)) * L.sum (fun l => Matrix.det (extensionMatrix G l))

-- A free element is comparable to no other element in P.
def IsFree {n : ℕ} (P : PartialOrder (Fin n)) (u : Fin n) : Prop :=
  ∀ v : Fin n, ¬ P.lt u v ∧ ¬ P.lt v u

-- The elements of P that are not free.
def nonFreeVertices {n : ℕ} (P : PartialOrder (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun u => ¬ IsFree P u)

-- Theorem 1. For some n, G and P, A_{G,P} has a nonreal root.
def Theorem_1 : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (P : PartialOrder (Fin n)) (z : ℂ),
    Polynomial.eval z (average G P) = 0 ∧ z.im ≠ 0

-- Theorem 2. With at most three nonfree elements, all roots are real for every G.
def Theorem_2 : Prop :=
  ∀ (n : ℕ) (P : PartialOrder (Fin n)), (nonFreeVertices P).card ≤ 3 →
    ∀ (G : SimpleGraph (Fin n)) (z : ℂ), Polynomial.eval z (average G P) = 0 → z.im = 0

end

end Outside

/-! # The statements above were written by another model from the text of the theorems alone. They follow from the proofs here. -/

open Finset

theorem Outside.linearExtensions_eq {n : ℕ} (P : PartialOrder (Fin n)) : Outside.linearExtensions P = Schubr.linearExtensions P := by
  ext l; simp [Outside.linearExtensions, Outside.IsLinearExtension, Schubr.linearExtensions]

theorem Outside.average_eval {n : ℕ} (G : SimpleGraph (Fin n)) (P : PartialOrder (Fin n)) (z : ℂ) :
    Polynomial.eval z (Outside.average G P) = Schubr.average G P z := by
  have h : ∀ l : Equiv.Perm (Fin n), Polynomial.eval z (Outside.extensionMatrix G l).det
      = (z • (1 : Matrix (Fin n) (Fin n) ℂ) + Complex.I • Schubr.skew G l).det := by
    intro l
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1; ext u v
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Outside.extensionMatrix, Matrix.of_apply, Outside.B, Schubr.skew,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_C, smul_eq_mul]
    congr 1
    · split_ifs <;> simp
    · by_cases ha : G.Adj u v
      · have hne : (l u).val ≠ (l v).val := fun e => ha.ne (l.injective (Fin.ext e))
        simp only [ha, true_and, ite_true, Fin.lt_def]
        split_ifs <;> first | omega | rfl
      · simp [ha]
  unfold Outside.average Schubr.average
  simp only [Outside.linearExtensions_eq, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum, h]
  ring

theorem Outside.theorem_1 : Outside.Theorem_1 := by
  by_contra h
  refine Schubr.not_conjecture fun n G P z hz => ?_
  by_contra hi
  exact h ⟨n, G, P, z, by rw [Outside.average_eval]; exact hz, hi⟩

open scoped Classical in
theorem Outside.theorem_2 : Outside.Theorem_2 := by
  intro n P hc G z hz
  rw [Outside.average_eval] at hz
  refine Schubr.at_most_three G P ⟨Outside.nonFreeVertices P, hc, fun v hv => ?_⟩ z hz
  obtain ⟨u, hu⟩ := hv
  refine mem_filter.2 ⟨mem_univ v, fun hn => ?_⟩
  exact hu.elim (hn u).2 (hn u).1

#print axioms Outside.theorem_1
#print axioms Outside.theorem_2
