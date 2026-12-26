module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
# Schubr's Conjecture 7.1 is false

`G` is a graph on `Fin n`, `P` a partial order on the same set. A labelling is a permutation `l`.
`average G P z` is the mean of `det (z + i B_l)` over the linear extensions `l` of `P`.
The conjecture says that all zeros of `average G P` are real.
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

/-- Conjecture 7.1: every zero of every such average is real. -/
def Conjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (P : PartialOrder (Fin n)) (z : ℂ),
    average G P z = 0 → z.im = 0

/-! ### The example: two disjoint squares and the chain `0 < 4 < 1 < 5` -/

/-- Edges of the squares `0123` and `4567`. -/
def adj (u v : Fin 8) : Bool :=
  (u.val / 4 == v.val / 4) && ((u.val + 1) % 4 == v.val % 4 || (v.val + 1) % 4 == u.val % 4)

def G8 : SimpleGraph (Fin 8) where
  Adj u v := adj u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Position in the chain `0 < 4 < 1 < 5`, and `0` for the free vertices. -/
def rk : Fin 8 → ℕ := ![1, 3, 0, 0, 2, 4, 0, 0]

def P8 : PartialOrder (Fin 8) where
  le u v := u = v ∨ (0 < rk u ∧ rk u < rk v)
  lt u v := 0 < rk u ∧ rk u < rk v
  le_refl u := Or.inl rfl
  le_trans := by decide
  le_antisymm := by decide
  lt_iff_le_not_ge := by decide

def lin (l : Equiv.Perm (Fin 8)) : Bool := decide (l 0 < l 4) && decide (l 4 < l 1) && decide (l 1 < l 5)
def c1 (l : Equiv.Perm (Fin 8)) : Bool :=
  (decide (l 0 < l 1) ^^ decide (l 1 < l 2)) ^^ (decide (l 2 < l 3) ^^ decide (l 3 < l 0))
def c2 (l : Equiv.Perm (Fin 8)) : Bool :=
  (decide (l 4 < l 5) ^^ decide (l 5 < l 6)) ^^ (decide (l 6 < l 7) ^^ decide (l 7 < l 4))


end Schubr
