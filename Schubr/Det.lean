module

public import Schubr.Defs

@[expose] public section

open Matrix Finset

namespace Schubr
theorem mem_ext (l : Equiv.Perm (Fin 8)) : l ∈ linearExtensions P8 ↔ lin l = true := by
  classical
  simp only [linearExtensions, mem_filter, mem_univ, true_and, lin, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨⟨h 0 4 (by change 0 < rk 0 ∧ rk 0 < rk 4; decide), h 4 1 (by change 0 < rk 4 ∧ rk 4 < rk 1; decide)⟩,
      h 1 5 (by change 0 < rk 1 ∧ rk 1 < rk 5; decide)⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩ u v huv
    change 0 < rk u ∧ rk u < rk v at huv
    fin_cases u <;> fin_cases v <;> first
      | (exfalso; revert huv; decide)
      | exact h1
      | exact h2
      | exact h3
      | exact h1.trans h2
      | exact h2.trans h3
      | exact (h1.trans h2).trans h3

/-- The determinant of one square; `a, b, c, d` are the signs around it. -/
theorem det_square (z a b c d : ℂ) (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) (hc : c ^ 2 = 1) (hd : d ^ 2 = 1) :
    (!![z, Complex.I * a, 0, Complex.I * -d; Complex.I * -a, z, Complex.I * b, 0;
        0, Complex.I * -b, z, Complex.I * c; Complex.I * d, 0, Complex.I * -c, z] : Matrix (Fin 4) (Fin 4) ℂ).det
      = z ^ 4 - 4 * z ^ 2 + 2 - 2 * (a * b * (c * d)) := by
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hI]; norm_num
  simp [det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring_nf
  simp only [hI, hI4, ha, hb, hc, hd]
  ring

/-- the sign on an edge -/
noncomputable def sg (l : Equiv.Perm (Fin 8)) (u v : Fin 8) : ℂ := if l u < l v then 1 else -1

theorem sg_sq (l u v) : sg l u v ^ 2 = 1 := by unfold sg; split_ifs <;> norm_num
theorem sg_swap (l : Equiv.Perm (Fin 8)) {u v : Fin 8} (h : u ≠ v) : sg l v u = -sg l u v := by
  have : l u ≠ l v := fun e => h (l.injective e)
  unfold sg
  rcases lt_or_gt_of_ne this with h | h
  · simp [h, not_lt.2 h.le]
  · simp [h, not_lt.2 h.le]

theorem sg_prod (l : Equiv.Perm (Fin 8)) (p q r s : Fin 8) :
    sg l p q * sg l q r * (sg l r s * sg l s p) =
      if ((decide (l p < l q) ^^ decide (l q < l r)) ^^ (decide (l r < l s) ^^ decide (l s < l p))) = true
        then -1 else 1 := by
  unfold sg
  by_cases h1 : l p < l q <;> by_cases h2 : l q < l r <;> by_cases h3 : l r < l s <;>
    by_cases h4 : l s < l p <;> simp [h1, h2, h3, h4]

theorem det_eq (l : Equiv.Perm (Fin 8)) (z : ℂ) :
    (z • (1 : Matrix (Fin 8) (Fin 8) ℂ) + Complex.I • skew G8 l).det
      = (z ^ 4 - 4 * z ^ 2 + if c1 l = true then 4 else 0) * (z ^ 4 - 4 * z ^ 2 + if c2 l = true then 4 else 0) := by
  have key : (z • (1 : Matrix (Fin 8) (Fin 8) ℂ) + Complex.I • skew G8 l).submatrix
        (finSumFinEquiv (m := 4) (n := 4)) (finSumFinEquiv (m := 4) (n := 4))
      = fromBlocks
        !![z, Complex.I * sg l 0 1, 0, Complex.I * -sg l 3 0; Complex.I * -sg l 0 1, z, Complex.I * sg l 1 2, 0;
          0, Complex.I * -sg l 1 2, z, Complex.I * sg l 2 3; Complex.I * sg l 3 0, 0, Complex.I * -sg l 2 3, z]
        0 0
        !![z, Complex.I * sg l 4 5, 0, Complex.I * -sg l 7 4; Complex.I * -sg l 4 5, z, Complex.I * sg l 5 6, 0;
          0, Complex.I * -sg l 5 6, z, Complex.I * sg l 6 7; Complex.I * sg l 7 4, 0, Complex.I * -sg l 6 7, z] := by
    rw [← sg_swap l (show (0 : Fin 8) ≠ 1 by decide), ← sg_swap l (show (1 : Fin 8) ≠ 2 by decide),
      ← sg_swap l (show (2 : Fin 8) ≠ 3 by decide), ← sg_swap l (show (3 : Fin 8) ≠ 0 by decide),
      ← sg_swap l (show (4 : Fin 8) ≠ 5 by decide), ← sg_swap l (show (5 : Fin 8) ≠ 6 by decide),
      ← sg_swap l (show (6 : Fin 8) ≠ 7 by decide), ← sg_swap l (show (7 : Fin 8) ≠ 4 by decide)]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [skew, G8, adj, sg, finSumFinEquiv]
  rw [← det_submatrix_equiv_self (finSumFinEquiv (m := 4) (n := 4)), key, det_fromBlocks_zero₂₁,
    det_square _ _ _ _ _ (sg_sq _ _ _) (sg_sq _ _ _) (sg_sq _ _ _) (sg_sq _ _ _),
    det_square _ _ _ _ _ (sg_sq _ _ _) (sg_sq _ _ _) (sg_sq _ _ _) (sg_sq _ _ _), sg_prod, sg_prod]
  unfold c1 c2
  congr 1 <;> split_ifs <;> ring


end Schubr
