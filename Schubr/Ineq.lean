module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-! # The inequality for three ordered points on `{0, ..., N-1}` -/

@[expose] public section

open Finset

namespace Schubr

/-- sum over `i < j < k < N` -/
def tri (N : ℕ) (φ : ℕ → ℕ → ℕ → ℝ) : ℝ :=
  ∑ j ∈ range N, ∑ i ∈ range j, ∑ k ∈ Ico (j + 1) N, φ i j k

/-- The core estimate: with `e 0 = e n = 0` replaced by nothing but the values of the partial sums. -/
theorem core (n : ℕ) (Q : ℕ → ℝ) (T : ℝ) (hsym : ∀ j ≤ n, Q (n - j) = T - Q j) :
    (∑ j ∈ range (n + 1), (j : ℝ) * (n - j)) * (∑ j ∈ range (n + 1), Q j * (T - Q j))
      ≤ (∑ j ∈ range (n + 1), Q j * (n - j)) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0; simp
  have hn' : (n : ℝ) ≠ 0 := by positivity
  set l := T / n with hl
  have hT : T = l * n := by rw [hl]; field_simp
  let e : ℕ → ℝ := fun j => Q j - l * j
  have he : ∑ j ∈ range (n + 1), e j = 0 := by
    have h1 : ∑ j ∈ range (n + 1), e j = ∑ j ∈ range (n + 1), -e j := by
      rw [← sum_range_reflect]
      refine sum_congr rfl fun j hj => ?_
      have hj' : j ≤ n := by simpa [Nat.lt_succ_iff] using hj
      have : n + 1 - 1 - j = n - j := by omega
      rw [this]; simp only [e]; rw [hsym j hj', Nat.cast_sub hj', hT]; ring
    rw [sum_neg_distrib] at h1; linarith
  set M := ∑ j ∈ range (n + 1), (j : ℝ) * (n - j)
  have hM : 0 ≤ M := sum_nonneg fun j hj => by
    have hj' : (j : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hj)
    exact mul_nonneg (Nat.cast_nonneg j) (sub_nonneg.2 hj')
  set E := ∑ j ∈ range (n + 1), e j * j
  set D := ∑ j ∈ range (n + 1), e j ^ 2
  have hA : ∑ j ∈ range (n + 1), Q j * (n - j) = l * M - E := by
    have : ∀ j ∈ range (n + 1), Q j * ((n : ℝ) - j) = l * (j * (n - j)) + (n * e j - e j * j) := fun j _ => by
      simp only [e]; ring
    rw [sum_congr rfl this, sum_add_distrib, ← mul_sum, sum_sub_distrib, ← mul_sum, he]; ring
  have hB : ∑ j ∈ range (n + 1), Q j * (T - Q j) = l ^ 2 * M - 2 * l * E - D := by
    have : ∀ j ∈ range (n + 1), Q j * (T - Q j) = l ^ 2 * (j * (n - j)) + (l * n * e j - 2 * l * (e j * j) - e j ^ 2) :=
      fun j _ => by simp only [e]; rw [hT]; ring
    rw [sum_congr rfl this, sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, he]
    ring
  rw [hA, hB]
  have hD : 0 ≤ D := sum_nonneg fun _ _ => sq_nonneg _
  nlinarith [mul_nonneg hM hD, sq_nonneg E]

/-- partial sums of the distances -/
def ps (q : ℕ → ℝ) (j : ℕ) : ℝ := ∑ d ∈ range j, q (d + 1)

theorem ps_left (q : ℕ → ℝ) (j : ℕ) : ∑ i ∈ range j, q (j - i) = ps q j := by
  unfold ps; rw [← sum_range_reflect]
  exact sum_congr rfl fun d hd => by congr 1; have := mem_range.1 hd; omega

theorem ps_right (q : ℕ → ℝ) (j N : ℕ) : ∑ k ∈ Ico (j + 1) N, q (k - j) = ps q (N - 1 - j) := by
  unfold ps; rw [sum_Ico_eq_sum_range]
  rw [show N - (j + 1) = N - 1 - j by omega]
  exact sum_congr rfl fun d _ => by congr 1; omega

/-- the sums over triples: number, adjacent distance, product of the adjacent distances -/
theorem tri_mul (N : ℕ) (f g : ℕ → ℝ) :
    tri N (fun i j k => f (j - i) * g (k - j)) = ∑ j ∈ range N, ps f j * ps g (N - 1 - j) := by
  unfold tri
  refine sum_congr rfl fun j _ => ?_
  rw [← ps_left, ← ps_right, sum_mul_sum]

theorem ps_one (j : ℕ) : ps (fun _ => 1) j = j := by simp [ps]

theorem ps_sym (N : ℕ) (q : ℕ → ℝ) (hq : ∀ d, 0 < d → d < N → q (N - d) = q d) (j : ℕ) (hj : j ≤ N - 1) :
    ps q (N - 1 - j) = ps q (N - 1) - ps q j := by
  have h1 : ps q (N - 1) = ps q j + ∑ d ∈ range (N - 1 - j), q (j + d + 1) := by
    unfold ps; rw [← sum_range_add_sum_Ico _ hj, sum_Ico_eq_sum_range]
  rw [h1, add_sub_cancel_left]
  unfold ps; rw [← sum_range_reflect]
  refine sum_congr rfl fun d hd => ?_
  have := mem_range.1 hd
  rw [← hq (j + d + 1) (by omega) (by omega)]; congr 1; omega

theorem tri_quad (N : ℕ) (q : ℕ → ℝ) (hq : ∀ d, 0 < d → d < N → q (N - d) = q d) :
    tri N (fun _ _ _ => 1) * tri N (fun i j k => q (j - i) * q (k - j)) ≤ tri N (fun i j _ => q (j - i)) ^ 2 := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; simp [tri]
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have h1 := tri_mul (n + 1) (fun _ => 1) (fun _ => 1)
  have h2 := tri_mul (n + 1) q q
  have h3 := tri_mul (n + 1) q (fun _ => 1)
  simp only [mul_one, ps_one, Nat.add_sub_cancel] at h1 h2 h3
  rw [h1, h2, h3]
  have hs : ∀ j ≤ n, ps q (n - j) = ps q n - ps q j := fun j hj => by
    simpa using ps_sym (n + 1) q hq j (by simpa using hj)
  have hc : ∀ j ∈ range (n + 1), ((n - j : ℕ) : ℝ) = n - j := fun j hj =>
    Nat.cast_sub (Nat.lt_succ_iff.1 (mem_range.1 hj))
  have := core n (ps q) (ps q n) hs
  have g1 : ∑ x ∈ range (n + 1), (x : ℝ) * ((n - x : ℕ) : ℝ) = ∑ x ∈ range (n + 1), (x : ℝ) * (n - x) :=
    sum_congr rfl fun j hj => by rw [hc j hj]
  have g2 : ∑ x ∈ range (n + 1), ps q x * ps q (n - x) = ∑ x ∈ range (n + 1), ps q x * (ps q n - ps q x) :=
    sum_congr rfl fun j hj => by rw [hs j (Nat.lt_succ_iff.1 (mem_range.1 hj))]
  have g3 : ∑ x ∈ range (n + 1), ps q x * ((n - x : ℕ) : ℝ) = ∑ x ∈ range (n + 1), ps q x * (n - x) :=
    sum_congr rfl fun j hj => by rw [hc j hj]
  rw [g1, g2, g3]
  exact this

theorem tri_congr {N : ℕ} {φ ψ : ℕ → ℕ → ℕ → ℝ} (h : ∀ i j k, i < j → j < k → k < N → φ i j k = ψ i j k) :
    tri N φ = tri N ψ :=
  sum_congr rfl fun j _ => sum_congr rfl fun i hi => sum_congr rfl fun k hk =>
    h i j k (mem_range.1 hi) (by have := (mem_Ico.1 hk).1; omega) (mem_Ico.1 hk).2

theorem tri_mono {N : ℕ} {φ ψ : ℕ → ℕ → ℕ → ℝ} (h : ∀ i j k, i < j → j < k → k < N → φ i j k ≤ ψ i j k) :
    tri N φ ≤ tri N ψ :=
  sum_le_sum fun j _ => sum_le_sum fun i hi => sum_le_sum fun k hk =>
    h i j k (mem_range.1 hi) (by have := (mem_Ico.1 hk).1; omega) (mem_Ico.1 hk).2

theorem tri_nonneg {N : ℕ} {φ : ℕ → ℕ → ℕ → ℝ} (h : ∀ i j k, i < j → j < k → k < N → 0 ≤ φ i j k) : 0 ≤ tri N φ := by
  have := tri_mono (N := N) (φ := fun _ _ _ => 0) h
  simpa [tri] using this

theorem tri_add (N : ℕ) (φ ψ : ℕ → ℕ → ℕ → ℝ) : tri N (fun i j k => φ i j k + ψ i j k) = tri N φ + tri N ψ := by
  simp [tri, sum_add_distrib]

theorem tri_smul (N : ℕ) (a : ℝ) (φ : ℕ → ℕ → ℕ → ℝ) : tri N (fun i j k => a * φ i j k) = a * tri N φ := by
  simp [tri, mul_sum]

/-- as a sum over a finite set, for Cauchy-Schwarz -/
theorem tri_eq_sigma (N : ℕ) (φ : ℕ → ℕ → ℕ → ℝ) : tri N φ =
    ∑ p ∈ (range N).sigma (fun j => range j ×ˢ Ico (j + 1) N), φ p.2.1 p.1 p.2.2 := by
  unfold tri; rw [sum_sigma]; exact sum_congr rfl fun j _ => by rw [sum_product]

theorem tri_cs (N : ℕ) (φ ψ : ℕ → ℕ → ℕ → ℝ) :
    tri N (fun i j k => φ i j k * ψ i j k) ^ 2 ≤ tri N (fun i j k => φ i j k ^ 2) * tri N (fun i j k => ψ i j k ^ 2) := by
  simp only [tri_eq_sigma]; exact sum_mul_sq_le_sq_mul_sq _ _ _

/-- reflection `x ↦ N - 1 - x` -/
theorem tri_reflect (N : ℕ) (φ : ℕ → ℕ → ℕ → ℝ) :
    tri N φ = tri N (fun i j k => φ (N - 1 - k) (N - 1 - j) (N - 1 - i)) := by
  simp only [tri_eq_sigma]
  refine sum_nbij' (fun p => ⟨N - 1 - p.1, (N - 1 - p.2.2, N - 1 - p.2.1)⟩)
    (fun p => ⟨N - 1 - p.1, (N - 1 - p.2.2, N - 1 - p.2.1)⟩) ?_ ?_ ?_ ?_ ?_
  all_goals
    rintro ⟨j, i, k⟩ hp
    simp only [mem_sigma, mem_range, mem_product, mem_Ico] at hp
  · simp only [mem_sigma, mem_range, mem_product, mem_Ico]; omega
  · simp only [mem_sigma, mem_range, mem_product, mem_Ico]; omega
  · have h1 : N - 1 - (N - 1 - j) = j := by omega
    have h2 : N - 1 - (N - 1 - i) = i := by omega
    have h3 : N - 1 - (N - 1 - k) = k := by omega
    simp only [h1, h2, h3]
  · have h1 : N - 1 - (N - 1 - j) = j := by omega
    have h2 : N - 1 - (N - 1 - i) = i := by omega
    have h3 : N - 1 - (N - 1 - k) = k := by omega
    simp only [h1, h2, h3]
  · have h1 : N - 1 - (N - 1 - j) = j := by omega
    have h2 : N - 1 - (N - 1 - i) = i := by omega
    have h3 : N - 1 - (N - 1 - k) = k := by omega
    simp only [h1, h2, h3]

theorem tri_adj (N : ℕ) (q : ℕ → ℝ) : tri N (fun _ j k => q (k - j)) = tri N (fun i j _ => q (j - i)) := by
  rw [tri_reflect]
  exact tri_congr fun i j k h1 h2 h3 => by congr 1; omega

/-- **Three ordered points.** `f, g` sit on the adjacent pairs, `h` on the outer pair. -/
theorem three_points (N : ℕ) (f g h : ℕ → ℝ) (hf : ∀ d, 0 ≤ f d) (hg : ∀ d, 0 ≤ g d) (hh : ∀ d, 0 ≤ h d)
    (sf : ∀ d, 0 < d → d < N → f (N - d) = f d) (sg : ∀ d, 0 < d → d < N → g (N - d) = g d) :
    tri N (fun _ _ _ => 1) * tri N (fun i j k => Real.sqrt (f (j - i) * g (k - j) * h (k - i))) ^ 2
      ≤ tri N (fun i j _ => f (j - i)) * tri N (fun i j _ => g (j - i)) * tri N (fun i _ k => h (k - i)) := by
  set F := tri N (fun i j _ => f (j - i)) with hF
  set G := tri N (fun i j _ => g (j - i)) with hG
  set H := tri N (fun i _ k => h (k - i)) with hH
  set M := tri N (fun _ _ _ => 1) with hM
  set S := tri N (fun i j k => Real.sqrt (f (j - i) * g (k - j) * h (k - i))) with hS
  have F0 : 0 ≤ F := tri_nonneg fun _ _ _ _ _ _ => hf _
  have G0 : 0 ≤ G := tri_nonneg fun _ _ _ _ _ _ => hg _
  have H0 : 0 ≤ H := tri_nonneg fun _ _ _ _ _ _ => hh _
  have M0 : 0 ≤ M := tri_nonneg fun _ _ _ _ _ _ => zero_le_one
  have S0 : 0 ≤ S := tri_nonneg fun _ _ _ _ _ _ => Real.sqrt_nonneg _
  -- for all weights s, t > 0
  have main : ∀ s t : ℝ, 0 < s → 0 < t → 4 * s * t * (M * S ^ 2) ≤ (s * F + t * G) ^ 2 * H := by
    intro s t hs ht
    let q : ℕ → ℝ := fun d => s * f d + t * g d
    have q0 : ∀ d, 0 ≤ q d := fun d => add_nonneg (mul_nonneg hs.le (hf d)) (mul_nonneg ht.le (hg d))
    have hS2 : 2 * Real.sqrt (s * t) * S ≤ tri N (fun i j k => Real.sqrt (q (j - i) * q (k - j)) * Real.sqrt (h (k - i))) := by
      have e1 : S = tri N (fun i j k => Real.sqrt (g (j - i) * f (k - j) * h (k - i))) := by
        rw [hS, tri_reflect]
        refine tri_congr fun i j k h1 h2 h3 => ?_
        rw [show N - 1 - j - (N - 1 - k) = k - j by omega, show N - 1 - i - (N - 1 - j) = j - i by omega,
          show N - 1 - i - (N - 1 - k) = k - i by omega, mul_comm (f _)]
      have e2 : 2 * Real.sqrt (s * t) * S = tri N (fun i j k => Real.sqrt (s * t) *
          (Real.sqrt (f (j - i) * g (k - j) * h (k - i)) + Real.sqrt (g (j - i) * f (k - j) * h (k - i)))) := by
        rw [tri_smul, tri_add, ← e1, ← hS]; ring
      rw [e2]
      refine tri_mono fun i j k _ _ _ => ?_
      set a := f (j - i); set b := g (k - j); set a' := f (k - j); set b' := g (j - i); set c := h (k - i)
      have ha : 0 ≤ a := hf _; have hb : 0 ≤ b := hg _; have ha' : 0 ≤ a' := hf _; have hb' : 0 ≤ b' := hg _
      rw [Real.sqrt_mul (mul_nonneg ha hb), Real.sqrt_mul (mul_nonneg hb' ha'), ← add_mul, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      apply Real.le_sqrt_of_sq_le
      change (Real.sqrt (s * t) * (Real.sqrt (a * b) + Real.sqrt (b' * a'))) ^ 2 ≤ (s * a + t * b') * (s * a' + t * b)
      have x1 := Real.sq_sqrt (mul_nonneg hs.le ht.le)
      have x2 := Real.sq_sqrt (mul_nonneg ha hb)
      have x3 := Real.sq_sqrt (mul_nonneg hb' ha')
      have x4 : 2 * (Real.sqrt (a * b) * Real.sqrt (b' * a')) * (s * t) ≤ s ^ 2 * (a * a') + t ^ 2 * (b * b') := by
        have y : Real.sqrt (a * b) * Real.sqrt (b' * a') = Real.sqrt (a * a') * Real.sqrt (b * b') := by
          rw [← Real.sqrt_mul (mul_nonneg ha hb), ← Real.sqrt_mul (mul_nonneg ha ha')]; congr 1; ring
        rw [y]
        have z1 := Real.sq_sqrt (mul_nonneg ha ha'); have z2 := Real.sq_sqrt (mul_nonneg hb hb')
        nlinarith [sq_nonneg (s * Real.sqrt (a * a') - t * Real.sqrt (b * b'))]
      have : (Real.sqrt (s * t) * (Real.sqrt (a * b) + Real.sqrt (b' * a'))) ^ 2
          = s * t * (a * b + b' * a' + 2 * (Real.sqrt (a * b) * Real.sqrt (b' * a'))) := by
        rw [mul_pow, x1, add_sq, x2, x3]; ring
      rw [this]; nlinarith
    have h2 : (2 * Real.sqrt (s * t) * S) ^ 2 ≤ tri N (fun i j k => q (j - i) * q (k - j)) * H := by
      refine (pow_le_pow_left₀ (by positivity) hS2 2).trans ((tri_cs N _ _).trans (le_of_eq ?_))
      congr 1
      · exact tri_congr fun i j k _ _ _ => Real.sq_sqrt (mul_nonneg (q0 _) (q0 _))
      · exact tri_congr fun i j k _ _ _ => Real.sq_sqrt (hh _)
    have h3 : M * tri N (fun i j k => q (j - i) * q (k - j)) ≤ (s * F + t * G) ^ 2 := by
      have := tri_quad N q (fun d h1 h2 => by simp only [q]; rw [sf d h1 h2, sg d h1 h2])
      rwa [show tri N (fun i j _ => q (j - i)) = s * F + t * G by simp only [q]; rw [tri_add, tri_smul, tri_smul]] at this
    have h4 : (2 * Real.sqrt (s * t) * S) ^ 2 = 4 * s * t * S ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hs.le ht.le)]; ring
    rw [h4] at h2
    calc 4 * s * t * (M * S ^ 2) = M * (4 * s * t * S ^ 2) := by ring
      _ ≤ M * (tri N (fun i j k => q (j - i) * q (k - j)) * H) := mul_le_mul_of_nonneg_left h2 M0
      _ = M * tri N (fun i j k => q (j - i) * q (k - j)) * H := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 H0
  -- choose the weights
  rcases eq_or_lt_of_le F0 with hF0 | hF0
  · have : S = 0 := by
      have hz : ∀ i j k, i < j → j < k → k < N → f (j - i) = 0 := by
        intro i j k h1 h2 h3
        have h4 : f (j - i) ≤ F := by
          rw [hF, tri_eq_sigma]
          exact single_le_sum (f := fun p : (_ : ℕ) × ℕ × ℕ => f (p.1 - p.2.1)) (fun _ _ => hf _)
            (show (⟨j, (i, k)⟩ : (_ : ℕ) × ℕ × ℕ) ∈ _ by
              simp only [mem_sigma, mem_range, mem_product, mem_Ico]; omega)
        exact le_antisymm (h4.trans hF0.symm.le) (hf _)
      rw [hS, tri_congr (ψ := fun _ _ _ => 0) fun i j k h1 h2 h3 => by rw [hz i j k h1 h2 h3]; simp]
      simp [tri]
    rw [this, ← hF0]; simp
  rcases eq_or_lt_of_le G0 with hG0 | hG0
  · have : S = 0 := by
      have hz : ∀ i j k, i < j → j < k → k < N → g (k - j) = 0 := by
        intro i j k h1 h2 h3
        have h4 : g (k - j) ≤ G := by
          rw [hG, ← tri_adj, tri_eq_sigma]
          exact single_le_sum (f := fun p : (_ : ℕ) × ℕ × ℕ => g (p.2.2 - p.1)) (fun _ _ => hg _)
            (show (⟨j, (i, k)⟩ : (_ : ℕ) × ℕ × ℕ) ∈ _ by
              simp only [mem_sigma, mem_range, mem_product, mem_Ico]; omega)
        exact le_antisymm (h4.trans hG0.symm.le) (hg _)
      rw [hS, tri_congr (ψ := fun _ _ _ => 0) fun i j k h1 h2 h3 => by rw [hz i j k h1 h2 h3]; simp]
      simp [tri]
    rw [this, ← hG0]; simp
  have := main G F hG0 hF0
  have hp : 0 < 4 * G * F := by positivity
  refine le_of_mul_le_mul_left ?_ hp
  calc 4 * G * F * (M * S ^ 2) ≤ (G * F + F * G) ^ 2 * H := this
    _ = 4 * G * F * (F * G * H) := by ring

/-- the two-factor step of the mixture inequality -/
theorem mix_two {α β A B C D : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : α + β ≤ 1) (h : 0 < α + β) :
    (1 - (α + β)) * (B ^ 2 * D ^ 2) + (α * A * D + β * B * C) ^ 2 / (α + β)
      ≤ ((1 - α) * B ^ 2 + α * A ^ 2) * ((1 - β) * D ^ 2 + β * C ^ 2) := by
  have : ((1 - α) * B ^ 2 + α * A ^ 2) * ((1 - β) * D ^ 2 + β * C ^ 2)
      - ((1 - (α + β)) * (B ^ 2 * D ^ 2) + (α * A * D + β * B * C) ^ 2 / (α + β))
      = α * β * ((B * D - A * C) ^ 2 + (1 - (α + β)) / (α + β) * (A * D - B * C) ^ 2) := by
    field_simp; ring
  have h2 : 0 ≤ α * β * ((B * D - A * C) ^ 2 + (1 - (α + β)) / (α + β) * (A * D - B * C) ^ 2) := by
    have := sub_nonneg.2 hs
    positivity
  linarith

/-- the mixture inequality: `A i` outer, `B i` adjacent -/
theorem mix_three {α β γ A1 B1 A2 B2 A3 B3 : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hs : α + β + γ = 1) :
    (α * (A1 * B2 * B3) + β * (B1 * A2 * B3) + γ * (B1 * B2 * A3)) ^ 2
      ≤ ((1 - α) * B1 ^ 2 + α * A1 ^ 2) * ((1 - β) * B2 ^ 2 + β * A2 ^ 2) * ((1 - γ) * B3 ^ 2 + γ * A3 ^ 2) := by
  have hγ' : γ = 1 - (α + β) := by linarith
  rcases eq_or_lt_of_le (add_nonneg hα hβ) with h | h
  · have h1 : α = 0 := by linarith
    have h2 : β = 0 := by linarith
    have h3 : γ = 1 := by linarith
    rw [h1, h2, h3]; exact le_of_eq (by ring)
  have h1 := mix_two (A := A1) (B := B1) (C := A2) (D := B2) hα hβ (by linarith) h
  have h3 : 0 ≤ (1 - γ) * B3 ^ 2 + γ * A3 ^ 2 := by
    have : 0 ≤ 1 - γ := by linarith
    positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 h3)
  set s := α + β
  set D := α * A1 * B2 + β * B1 * A2
  have e : (1 - s) * (B1 ^ 2 * B2 ^ 2) + (α * A1 * B2 + β * B1 * A2) ^ 2 / s = γ * (B1 * B2) ^ 2 + D ^ 2 / s := by
    rw [hγ']; ring
  rw [e, show 1 - γ = s by linarith]
  have : (γ * (B1 * B2) ^ 2 + D ^ 2 / s) * (s * B3 ^ 2 + γ * A3 ^ 2) - (D * B3 + γ * (B1 * B2 * A3)) ^ 2
      = γ * s * (B1 * B2 * B3 - D * A3 / s) ^ 2 := by
    field_simp; ring
  have h5 : 0 ≤ γ * s * (B1 * B2 * B3 - D * A3 / s) ^ 2 := by positivity
  have h6 : α * (A1 * B2 * B3) + β * (B1 * A2 * B3) + γ * (B1 * B2 * A3) = D * B3 + γ * (B1 * B2 * A3) := by
    simp only [D]; ring
  rw [h6]; linarith

end Schubr
