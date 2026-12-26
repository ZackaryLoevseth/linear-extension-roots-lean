import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Schubr's Conjecture 7.1 is false

`G` is a graph on `Fin n`, `P` a partial order on the same set. A labelling is a permutation `l`.
`average G P z` is the mean of `det (z + i B_l)` over the linear extensions `l` of `P`.
The conjecture says that all zeros of `average G P` are real.
-/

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
