module

public import Schubr.Det
public import Schubr.Count

@[expose] public section

open Matrix Finset

namespace Schubr
theorem ext_eq : linearExtensions P8 = univ.filter fun l : Equiv.Perm (Fin 8) => lin l = true := by
  ext l; simp [mem_ext]

theorem sum_ind (c : Equiv.Perm (Fin 8) → Bool) :
    ∑ l ∈ univ.filter (fun l : Equiv.Perm (Fin 8) => lin l = true), (if c l = true then (1 : ℂ) else 0)
      = (univ.filter fun l : Equiv.Perm (Fin 8) => (lin l && c l) = true).card := by
  rw [sum_boole, filter_filter]; simp only [Bool.and_eq_true]

/-- `105 * average = 105 h^2 + 252 h + 152` with `h = z^4 - 4 z^2`. -/
theorem average_eq (z : ℂ) :
    average G8 P8 z = ((z ^ 4 - 4 * z ^ 2) ^ 2 + 12 / 5 * (z ^ 4 - 4 * z ^ 2) + 152 / 105) := by
  have hs : ∀ l : Equiv.Perm (Fin 8), (z • (1 : Matrix (Fin 8) (Fin 8) ℂ) + Complex.I • skew G8 l).det
      = (z ^ 4 - 4 * z ^ 2) ^ 2 + 4 * (z ^ 4 - 4 * z ^ 2) * (if c1 l = true then (1 : ℂ) else 0)
        + 4 * (z ^ 4 - 4 * z ^ 2) * (if c2 l = true then (1 : ℂ) else 0)
        + 16 * (if (c1 l && c2 l) = true then (1 : ℂ) else 0) := by
    intro l
    rw [det_eq]
    cases c1 l <;> cases c2 l <;> simp <;> ring
  unfold average
  rw [ext_eq, sum_congr rfl fun l _ => hs l]
  simp only [sum_add_distrib, ← mul_sum, sum_ind, cards.1, cards.2.1, cards.2.2.1, cards.2.2.2, sum_const, nsmul_eq_mul]
  push_cast
  ring

/-- Every complex number is a square. -/
theorem exists_sq (w : ℂ) : ∃ z : ℂ, z ^ 2 = w := by
  have h0 : 0 ≤ w.re ^ 2 + w.im ^ 2 := by positivity
  set r := Real.sqrt (w.re ^ 2 + w.im ^ 2) with hr
  have hr2 : r ^ 2 = w.re ^ 2 + w.im ^ 2 := Real.sq_sqrt h0
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have h1 : 0 ≤ (r + w.re) / 2 := by nlinarith [sq_nonneg w.im]
  have h2 : 0 ≤ (r - w.re) / 2 := by nlinarith [sq_nonneg w.im]
  have e1 := Real.sq_sqrt h1
  have e2 := Real.sq_sqrt h2
  have e3 : (Real.sqrt ((r + w.re) / 2) * Real.sqrt ((r - w.re) / 2)) = |w.im| / 2 := by
    rw [← Real.sqrt_mul h1, show (r + w.re) / 2 * ((r - w.re) / 2) = (|w.im| / 2) ^ 2 by
      rw [div_pow, sq_abs]; linear_combination hr2 / 4]
    exact Real.sqrt_sq (by positivity)
  rcases le_total 0 w.im with h | h
  · refine ⟨⟨Real.sqrt ((r + w.re) / 2), Real.sqrt ((r - w.re) / 2)⟩, ?_⟩
    rw [abs_of_nonneg h] at e3
    apply Complex.ext
    · simp only [sq, Complex.mul_re]; linear_combination e1 - e2
    · simp only [sq, Complex.mul_im]; linear_combination 2 * e3
  · refine ⟨⟨Real.sqrt ((r + w.re) / 2), -Real.sqrt ((r - w.re) / 2)⟩, ?_⟩
    rw [abs_of_nonpos h] at e3
    apply Complex.ext
    · simp only [sq, Complex.mul_re]; linear_combination e1 - e2
    · simp only [sq, Complex.mul_im]; linear_combination -2 * e3

/-- The average of the example has no real zero. -/
theorem no_real_zero (x : ℝ) : average G8 P8 x ≠ 0 := by
  rw [average_eq]
  intro h
  have h' : ((x ^ 4 - 4 * x ^ 2) ^ 2 + 12 / 5 * (x ^ 4 - 4 * x ^ 2) + 152 / 105 : ℝ) = 0 := by
    apply Complex.ofReal_injective; push_cast; exact h
  nlinarith [sq_nonneg (x ^ 4 - 4 * x ^ 2 + 6 / 5)]

/-- Schubr's Conjecture 7.1 is false. -/
theorem not_conjecture : ¬ Conjecture := by
  intro H
  have hs : ((Real.sqrt 336 : ℝ) : ℂ) ^ 2 = 336 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  obtain ⟨w, hw⟩ := exists_sq (4 + (-252 + Complex.I * (Real.sqrt 336 : ℝ)) / 210)
  obtain ⟨z, hz⟩ := exists_sq (2 + w)
  have h4 : z ^ 4 - 4 * z ^ 2 = (-252 + Complex.I * (Real.sqrt 336 : ℝ)) / 210 := by
    linear_combination (z ^ 2 + w - 2) * hz + hw
  have h0 : average G8 P8 z = 0 := by
    rw [average_eq, h4]
    linear_combination (1 / 44100 : ℂ) * (((Real.sqrt 336 : ℝ) : ℂ) ^ 2 * Complex.I_sq - hs)
  have him := H 8 G8 P8 z h0
  have hzr : z = ((z.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [him]
  rw [hzr] at h0
  exact no_real_zero _ h0


end Schubr
#print axioms Schubr.not_conjecture
#print axioms Schubr.no_real_zero
