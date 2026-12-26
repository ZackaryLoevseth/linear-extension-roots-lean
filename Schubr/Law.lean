module

public import Schubr.Ineq
public import Mathlib.Algebra.BigOperators.Fin

/-! # The inequality for three points with any law on their six orders -/

@[expose] public section

open Finset

namespace Schubr

/-- distance of two grid points -/
def dd (i j : ℕ) : ℕ := (i - j) + (j - i)

/-- weights of the six orders `abc, acb, bac, bca, cab, cba` of the positions `i, j, k` of `a, b, c` -/
def wt (l : Fin 6 → ℝ) (i j k : ℕ) : ℝ :=
  (if i < j ∧ j < k then l 0 else 0) + (if i < k ∧ k < j then l 1 else 0) + (if j < i ∧ i < k then l 2 else 0)
    + (if j < k ∧ k < i then l 3 else 0) + (if k < i ∧ i < j then l 4 else 0) + (if k < j ∧ j < i then l 5 else 0)

theorem wt_nonneg {l : Fin 6 → ℝ} (hl : ∀ i, 0 ≤ l i) (i j k : ℕ) : 0 ≤ wt l i j k := by
  unfold wt
  have h := hl 0; have h1 := hl 1; have h2 := hl 2; have h3 := hl 3; have h4 := hl 4; have h5 := hl 5
  have : ∀ (p : Prop) [Decidable p] (a : ℝ), 0 ≤ a → 0 ≤ if p then a else 0 := fun p _ a ha => by split_ifs <;> simp [ha]
  have := this (i < j ∧ j < k) _ h
  positivity

/-- triple sum -/
def T3 (N : ℕ) (φ : ℕ → ℕ → ℕ → ℝ) : ℝ := ∑ i ∈ range N, ∑ j ∈ range N, ∑ k ∈ range N, φ i j k

theorem T3_12 (N : ℕ) (φ : ℕ → ℕ → ℕ → ℝ) : T3 N φ = T3 N fun i j k => φ j i k := sum_comm
theorem T3_23 (N : ℕ) (φ : ℕ → ℕ → ℕ → ℝ) : T3 N φ = T3 N fun i j k => φ i k j := sum_congr rfl fun _ _ => sum_comm
theorem T3_add (N : ℕ) (φ ψ : ℕ → ℕ → ℕ → ℝ) : T3 N (fun i j k => φ i j k + ψ i j k) = T3 N φ + T3 N ψ := by
  simp only [T3, sum_add_distrib]

theorem T3_mono {N : ℕ} {φ ψ : ℕ → ℕ → ℕ → ℝ} (h : ∀ i j k, i < N → j < N → k < N → φ i j k ≤ ψ i j k) :
    T3 N φ ≤ T3 N ψ :=
  sum_le_sum fun i hi => sum_le_sum fun j hj => sum_le_sum fun k hk => h i j k (mem_range.1 hi) (mem_range.1 hj) (mem_range.1 hk)

theorem T3_tri (N : ℕ) (a : ℝ) (φ : ℕ → ℕ → ℕ → ℝ) :
    T3 N (fun i j k => (if i < j ∧ j < k then a else 0) * φ i j k) = a * tri N φ := by
  rw [T3_12]
  unfold T3 tri
  rw [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj := mem_range.1 hj
  have e1 : range j = (range N).filter (· < j) := by ext i; simp only [mem_range, mem_filter]; omega
  have e2 : Ico (j + 1) N = (range N).filter (j < ·) := by ext i; simp only [mem_range, mem_filter, mem_Ico]; omega
  rw [e1, sum_filter, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i < j
  · simp only [h, true_and, ite_true]
    rw [e2, sum_filter, mul_sum]
    exact sum_congr rfl fun k _ => by split_ifs <;> simp
  · simp [h]

theorem sum_wt (N : ℕ) (l : Fin 6 → ℝ) (φ : ℕ → ℕ → ℕ → ℝ) : T3 N (fun i j k => wt l i j k * φ i j k)
    = l 0 * tri N (fun x y z => φ x y z) + l 1 * tri N (fun x y z => φ x z y) + l 2 * tri N (fun x y z => φ y x z)
      + l 3 * tri N (fun x y z => φ z x y) + l 4 * tri N (fun x y z => φ y z x) + l 5 * tri N (fun x y z => φ z y x) := by
  unfold wt
  simp only [add_mul]
  rw [T3_add, T3_add, T3_add, T3_add, T3_add, ← T3_tri N (l 0), ← T3_tri N (l 1), ← T3_tri N (l 2), ← T3_tri N (l 3),
    ← T3_tri N (l 4), ← T3_tri N (l 5)]
  congr 1; congr 1; congr 1; congr 1; congr 1
  · exact T3_23 _ _
  · exact T3_12 _ _
  · rw [T3_12, T3_23]
  · rw [T3_23, T3_12]
  · rw [T3_12, T3_23, T3_12]

/-- **Three points with any law on their orders.** -/
theorem law_ineq (N : ℕ) {l : Fin 6 → ℝ} (hl : ∀ i, 0 ≤ l i) (hs : ∑ i, l i = 1) {f g h : ℕ → ℝ}
    (hf : ∀ d, 0 ≤ f d) (hg : ∀ d, 0 ≤ g d) (hh : ∀ d, 0 ≤ h d)
    (sf : ∀ d, 0 < d → d < N → f (N - d) = f d) (sg : ∀ d, 0 < d → d < N → g (N - d) = g d)
    (sh : ∀ d, 0 < d → d < N → h (N - d) = h d) :
    T3 N (wt l) * T3 N (fun i j k => wt l i j k * Real.sqrt (f (dd i j) * g (dd i k) * h (dd j k))) ^ 2
      ≤ T3 N (fun i j k => wt l i j k * f (dd i j)) * T3 N (fun i j k => wt l i j k * g (dd i k))
        * T3 N (fun i j k => wt l i j k * h (dd j k)) := by
  have hs' : l 0 + l 1 + l 2 + l 3 + l 4 + l 5 = 1 := by rw [← hs]; simp [Fin.sum_univ_succ]; ring
  have adj : ∀ q : ℕ → ℝ, tri N (fun x y _ => q (dd x y)) = tri N (fun i j _ => q (j - i)) ∧
      tri N (fun x y _ => q (dd y x)) = tri N (fun i j _ => q (j - i)) ∧
      tri N (fun _ y z => q (dd y z)) = tri N (fun i j _ => q (j - i)) ∧
      tri N (fun _ y z => q (dd z y)) = tri N (fun i j _ => q (j - i)) ∧
      tri N (fun x _ z => q (dd x z)) = tri N (fun i _ k => q (k - i)) ∧
      tri N (fun x _ z => q (dd z x)) = tri N (fun i _ k => q (k - i)) := by
    intro q
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact tri_congr fun i j k _ _ _ => by unfold dd; congr 1; omega
    · exact tri_congr fun i j k _ _ _ => by unfold dd; congr 1; omega
    · rw [← tri_adj]; exact tri_congr fun i j k _ _ _ => by unfold dd; congr 1; omega
    · rw [← tri_adj]; exact tri_congr fun i j k _ _ _ => by unfold dd; congr 1; omega
    · exact tri_congr fun i j k _ _ _ => by unfold dd; congr 1; omega
    · exact tri_congr fun i j k _ _ _ => by unfold dd; congr 1; omega
  obtain ⟨F, hF⟩ : ∃ F : (ℕ → ℝ) → ℝ, ∀ q, F q = tri N (fun i j _ => q (j - i)) := ⟨_, fun _ => rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : (ℕ → ℝ) → ℝ, ∀ q, H q = tri N (fun i _ k => q (k - i)) := ⟨_, fun _ => rfl⟩
  simp only [← hF, ← hH] at adj
  set M := tri N (fun _ _ _ => 1) with hM
  have M0 : 0 ≤ M := tri_nonneg fun _ _ _ _ _ _ => zero_le_one
  have F0 : ∀ q : ℕ → ℝ, (∀ d, 0 ≤ q d) → 0 ≤ F q := fun q hq => by rw [hF]; exact tri_nonneg fun _ _ _ _ _ _ => hq _
  have H0 : ∀ q : ℕ → ℝ, (∀ d, 0 ≤ q d) → 0 ≤ H q := fun q hq => by rw [hH]; exact tri_nonneg fun _ _ _ _ _ _ => hq _
  -- each of the six orders
  have key : ∀ (p q r : ℕ → ℝ), (∀ d, 0 ≤ p d) → (∀ d, 0 ≤ q d) → (∀ d, 0 ≤ r d) →
      (∀ d, 0 < d → d < N → p (N - d) = p d) → (∀ d, 0 < d → d < N → q (N - d) = q d) →
      ∀ ψ : ℕ → ℕ → ℕ → ℝ, (∀ i j k, i < j → j < k → ψ i j k = p (j - i) * q (k - j) * r (k - i)) →
      Real.sqrt M * tri N (fun i j k => Real.sqrt (ψ i j k)) ≤ Real.sqrt (F p) * Real.sqrt (F q) * Real.sqrt (H r) := by
    intro p q r hp hq hr sp sq ψ hψ
    rw [tri_congr (ψ := fun i j k => Real.sqrt (p (j - i) * q (k - j) * r (k - i))) fun i j k h1 h2 _ => by
      rw [hψ i j k h1 h2], hF, hF, hH]
    have := three_points N p q r hp hq hr sp sq
    rw [← hF, ← hF, ← hH] at this ⊢
    rw [← Real.sqrt_mul (F0 p hp), ← Real.sqrt_mul (mul_nonneg (F0 p hp) (F0 q hq))]
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt M0]; exact this
  have k0 := key f h g hf hh hg sf sh (fun x y z => f (dd x y) * g (dd x z) * h (dd y z)) fun i j k h1 h2 => by
    unfold dd; rw [show i - j + (j - i) = j - i by omega, show i - k + (k - i) = k - i by omega,
      show j - k + (k - j) = k - j by omega]; ring
  have k1 := key g h f hg hh hf sg sh (fun x y z => f (dd x z) * g (dd x y) * h (dd z y)) fun i j k h1 h2 => by
    unfold dd; rw [show i - j + (j - i) = j - i by omega, show i - k + (k - i) = k - i by omega,
      show k - j + (j - k) = k - j by omega]; ring
  have k2 := key f g h hf hg hh sf sg (fun x y z => f (dd y x) * g (dd y z) * h (dd x z)) fun i j k h1 h2 => by
    unfold dd; rw [show j - i + (i - j) = j - i by omega, show i - k + (k - i) = k - i by omega,
      show j - k + (k - j) = k - j by omega]
  have k3 := key h g f hh hg hf sh sg (fun x y z => f (dd z x) * g (dd z y) * h (dd x y)) fun i j k h1 h2 => by
    unfold dd; rw [show i - j + (j - i) = j - i by omega, show k - i + (i - k) = k - i by omega,
      show k - j + (j - k) = k - j by omega]; ring
  have k4 := key g f h hg hf hh sg sf (fun x y z => f (dd y z) * g (dd y x) * h (dd z x)) fun i j k h1 h2 => by
    unfold dd; rw [show j - i + (i - j) = j - i by omega, show k - i + (i - k) = k - i by omega,
      show j - k + (k - j) = k - j by omega]; ring
  have k5 := key h f g hh hf hg sh sf (fun x y z => f (dd z y) * g (dd z x) * h (dd y x)) fun i j k h1 h2 => by
    unfold dd; rw [show j - i + (i - j) = j - i by omega, show k - i + (i - k) = k - i by omega,
      show k - j + (j - k) = k - j by omega]; ring
  have e0 : T3 N (wt l) = M := by
    have := sum_wt N l (fun _ _ _ => 1)
    simp only [mul_one] at this
    rw [show T3 N (wt l) = T3 N (fun i j k => wt l i j k) from rfl, this, ← hM]
    linear_combination M * hs'
  have e1 := sum_wt N l (fun i j k => f (dd i j))
  have e2 := sum_wt N l (fun i j k => g (dd i k))
  have e3 := sum_wt N l (fun i j k => h (dd j k))
  have e4 := sum_wt N l (fun i j k => Real.sqrt (f (dd i j) * g (dd i k) * h (dd j k)))
  simp only [(adj f).1, (adj f).2.1, (adj f).2.2.1, (adj f).2.2.2.1, (adj f).2.2.2.2.1, (adj f).2.2.2.2.2] at e1
  simp only [(adj g).1, (adj g).2.1, (adj g).2.2.1, (adj g).2.2.2.1, (adj g).2.2.2.2.1, (adj g).2.2.2.2.2] at e2
  simp only [(adj h).1, (adj h).2.1, (adj h).2.2.1, (adj h).2.2.2.1, (adj h).2.2.2.2.1, (adj h).2.2.2.2.2] at e3
  set S := T3 N (fun i j k => wt l i j k * Real.sqrt (f (dd i j) * g (dd i k) * h (dd j k)))
  have S0 : 0 ≤ S := sum_nonneg fun i _ => sum_nonneg fun j _ => sum_nonneg fun k _ =>
    mul_nonneg (wt_nonneg hl _ _ _) (Real.sqrt_nonneg _)
  rw [e0, e1, e2, e3]
  have hb : Real.sqrt M * S ≤ (l 1 + l 3) * (Real.sqrt (H f) * Real.sqrt (F g) * Real.sqrt (F h))
      + (l 0 + l 5) * (Real.sqrt (F f) * Real.sqrt (H g) * Real.sqrt (F h))
      + (l 2 + l 4) * (Real.sqrt (F f) * Real.sqrt (F g) * Real.sqrt (H h)) := by
    rw [e4]
    have := mul_le_mul_of_nonneg_left k0 (hl 0)
    have := mul_le_mul_of_nonneg_left k1 (hl 1)
    have := mul_le_mul_of_nonneg_left k2 (hl 2)
    have := mul_le_mul_of_nonneg_left k3 (hl 3)
    have := mul_le_mul_of_nonneg_left k4 (hl 4)
    have := mul_le_mul_of_nonneg_left k5 (hl 5)
    linarith
  have hm := mix_three (α := l 1 + l 3) (β := l 0 + l 5) (γ := l 2 + l 4) (A1 := Real.sqrt (H f)) (B1 := Real.sqrt (F f))
    (A2 := Real.sqrt (H g)) (B2 := Real.sqrt (F g)) (A3 := Real.sqrt (H h)) (B3 := Real.sqrt (F h))
    (add_nonneg (hl 1) (hl 3)) (add_nonneg (hl 0) (hl 5)) (add_nonneg (hl 2) (hl 4)) (by linarith)
  have h1 := (pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) S0) hb 2).trans hm
  rw [mul_pow, Real.sq_sqrt M0, Real.sq_sqrt (F0 f hf), Real.sq_sqrt (F0 g hg), Real.sq_sqrt (F0 h hh),
    Real.sq_sqrt (H0 f hf), Real.sq_sqrt (H0 g hg), Real.sq_sqrt (H0 h hh)] at h1
  refine h1.trans (le_of_eq ?_)
  rw [show (1 : ℝ) - (l 1 + l 3) = l 0 + l 2 + l 4 + l 5 by linarith, show (1 : ℝ) - (l 0 + l 5) = l 1 + l 2 + l 3 + l 4 by linarith,
    show (1 : ℝ) - (l 2 + l 4) = l 0 + l 1 + l 3 + l 5 by linarith]
  ring

end Schubr
