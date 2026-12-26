import Schubr.Limit
import Schubr.Defs
import Mathlib.Order.Extension.Linear
import Mathlib.Data.Fintype.Sort

/-! # At most three elements that are not free: all roots are real -/

open Finset

namespace Schubr

variable {n : ℕ}

/-- `v` is comparable to another element -/
def Marked (P : PartialOrder (Fin n)) (v : Fin n) : Prop := ∃ u, P.lt u v ∨ P.lt v u

/-- the edge weights of a graph -/
noncomputable def adjW (G : SimpleGraph (Fin n)) (u v : Fin n) : ℝ := by classical exact if G.Adj u v then 1 else 0

theorem adjW_symm (G : SimpleGraph (Fin n)) (u v : Fin n) : adjW G u v = adjW G v u := by
  unfold adjW
  split_ifs with h1 h2 h2 <;> first | rfl | exact absurd h1.symm h2 | exact absurd h2.symm h1

theorem exists_extension {α : Type*} [PartialOrder α] [Fintype α] (hα : Fintype.card α = n) :
    ∃ l : α ≃ Fin n, ∀ u v, u < v → l u < l v := by
  have _ : Fintype (LinearExtension α) := inferInstanceAs (Fintype α)
  have hc : Nat.card (LinearExtension α) = n := (Nat.card_eq_fintype_card (α := α)).trans hα
  let o : LinearExtension α ≃o Fin n := (Fintype.orderIsoFinOfCardEq _ (Nat.card_eq_fintype_card.symm.trans hc)).symm
  let t : α → LinearExtension α := toLinearExtension
  have ht : Function.Injective t := fun a b h => h
  have hs : StrictMono t := toLinearExtension.monotone.strictMono_of_injective ht
  have hl : Function.Injective fun v => o (t v) := fun a b h => ht (o.injective h)
  refine ⟨Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).2 ⟨hl, by simp [hα]⟩), fun u v h => ?_⟩
  exact o.strictMono (hs h)

theorem linearExtensions_nonempty (P : PartialOrder (Fin n)) : (linearExtensions P).Nonempty := by
  obtain ⟨l, hl⟩ := @exists_extension n (Fin n) P _ (Fintype.card_fin n)
  exact ⟨l, by simp only [linearExtensions, mem_filter, mem_univ, true_and]; exact hl⟩

open Classical in
/-- the weights of the six orders that respect the relations `AB, AC, BA, BC, CA, CB` -/
noncomputable def kk (AB AC BA BC CA CB : Prop) : Fin 6 → ℝ :=
  ![if ¬BA ∧ ¬CA ∧ ¬CB then 1 else 0, if ¬CA ∧ ¬BA ∧ ¬BC then 1 else 0, if ¬AB ∧ ¬CB ∧ ¬CA then 1 else 0,
    if ¬CB ∧ ¬AB ∧ ¬AC then 1 else 0, if ¬AC ∧ ¬BC ∧ ¬BA then 1 else 0, if ¬BC ∧ ¬AC ∧ ¬AB then 1 else 0]

open Classical in
theorem kk_nonneg (AB AC BA BC CA CB : Prop) (i : Fin 6) : 0 ≤ kk AB AC BA BC CA CB i := by
  have h : ∀ (p : Prop) [Decidable p], (0 : ℝ) ≤ if p then 1 else 0 := fun p _ => by split_ifs <;> norm_num
  fin_cases i <;> exact h _

open Classical in
theorem kk_wt (AB AC BA BC CA CB : Prop) {i j k : ℕ} (h1 : i ≠ j) (h2 : i ≠ k) (h3 : j ≠ k) :
    wt (kk AB AC BA BC CA CB) i j k = if (AB → i < j) ∧ (AC → i < k) ∧ (BA → j < i) ∧ (BC → j < k) ∧ (CA → k < i) ∧ (CB → k < j)
      then 1 else 0 := by
  have e : kk AB AC BA BC CA CB 0 = (if ¬BA ∧ ¬CA ∧ ¬CB then 1 else 0) ∧ kk AB AC BA BC CA CB 1 = (if ¬CA ∧ ¬BA ∧ ¬BC then 1 else 0)
      ∧ kk AB AC BA BC CA CB 2 = (if ¬AB ∧ ¬CB ∧ ¬CA then 1 else 0) ∧ kk AB AC BA BC CA CB 3 = (if ¬CB ∧ ¬AB ∧ ¬AC then 1 else 0)
      ∧ kk AB AC BA BC CA CB 4 = (if ¬AC ∧ ¬BC ∧ ¬BA then 1 else 0) ∧ kk AB AC BA BC CA CB 5 = (if ¬BC ∧ ¬AC ∧ ¬AB then 1 else 0) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := e
  have cg : ∀ (p q : Prop) [Decidable p] [Decidable q], (p ↔ q) → (if p then (1 : ℝ) else 0) = if q then 1 else 0 :=
    fun p q _ _ h => by simp only [h]
  unfold wt
  rw [e0, e1, e2, e3, e4, e5]
  rcases lt_or_gt_of_ne h1 with a1 | a1 <;> rcases lt_or_gt_of_ne h2 with a2 | a2 <;> rcases lt_or_gt_of_ne h3 with a3 | a3 <;>
    first
    | omega
    | (simp only [a1, a2, a3, a1.not_gt, a2.not_gt, a3.not_gt, and_true, true_and, and_false, ite_true, ite_false,
        add_zero, zero_add, imp_false, implies_true]
       try (refine cg _ _ ?_; tauto))

theorem det_label (G : SimpleGraph (Fin n)) (l : Equiv.Perm (Fin n)) (z : ℂ) :
    (z • (1 : Matrix (Fin n) (Fin n) ℂ) + Complex.I • skew G l).det
      = evC (cf (adjW G) fun v => (l v).val) univ fun _ => z := by
  rw [evC_cf (adjW_symm G), res_univ]
  congr 1; ext u v
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul, iW, skew, adjW, sgn, Fin.lt_def]
  congr 1
  · split_ifs <;> simp
  · by_cases h : G.Adj u v
    · have : (l u).val ≠ (l v).val := fun e => h.ne (l.injective (Fin.ext e))
      simp only [h, ite_true]
      split_ifs <;> first | omega | simp
    · simp [h]

/-- the average as a value of the averaged multiaffine polynomial -/
theorem average_eq_ev (G : SimpleGraph (Fin n)) (P : PartialOrder (Fin n)) (z : ℂ) :
    average G P z = evC (fun S => ∑ l ∈ linearExtensions P, 1 * cf (adjW G) (fun v => (l v).val) S) univ (fun _ => z)
      / (linearExtensions P).card := by
  unfold average
  rw [evC_sum]
  congr 1
  exact sum_congr rfl fun l _ => by rw [det_label]; simp

/-- averages of stable polynomials with real coefficients: no zero off the real line -/
theorem real_of_stable {c : Finset (Fin n) → ℝ} (h : Stable c univ) {z : ℂ} (hz : evC c univ (fun _ => z) = 0) : z.im = 0 := by
  rcases lt_trichotomy z.im 0 with h1 | h1 | h1
  · exfalso
    refine h (fun _ => (starRingEnd ℂ) z) (fun _ => by simpa using h1) ?_
    have := congrArg (starRingEnd ℂ) hz
    rw [map_zero] at this
    rw [← this]
    unfold evC ev
    simp [map_sum, map_mul]
  · exact h1
  · exact absurd hz (h _ fun _ => h1)

/-- **Three marks.** If all relations of `P` are among three elements, the average has only real roots. -/
theorem three_marks (G : SimpleGraph (Fin n)) (P : PartialOrder (Fin n)) {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hP : ∀ u v, P.lt u v → (u = a ∨ u = b ∨ u = c) ∧ (v = a ∨ v = b ∨ v = c)) (z : ℂ) (hz : average G P z = 0) : z.im = 0 := by
  classical
  have irr : ∀ u, ¬P.lt u u := fun u h => (letI := P; lt_irrefl u h)
  -- the weights of the six orders
  obtain ⟨k, hk⟩ : ∃ k, k = kk (P.lt a b) (P.lt a c) (P.lt b a) (P.lt b c) (P.lt c a) (P.lt c b) := ⟨_, rfl⟩
  have k0 : ∀ i, 0 ≤ k i := fun i => by rw [hk]; exact kk_nonneg _ _ _ _ _ _ i
  have hwt : ∀ l : Equiv.Perm (Fin n), wt k (l a).val (l b).val (l c).val = if l ∈ linearExtensions P then 1 else 0 := by
    intro l
    have h1 : (l a).val ≠ (l b).val := fun e => hab (l.injective (Fin.ext e))
    have h2 : (l a).val ≠ (l c).val := fun e => hac (l.injective (Fin.ext e))
    have h3 : (l b).val ≠ (l c).val := fun e => hbc (l.injective (Fin.ext e))
    have hm : l ∈ linearExtensions P ↔ ((P.lt a b → (l a).val < (l b).val) ∧ (P.lt a c → (l a).val < (l c).val)
        ∧ (P.lt b a → (l b).val < (l a).val) ∧ (P.lt b c → (l b).val < (l c).val) ∧ (P.lt c a → (l c).val < (l a).val)
        ∧ (P.lt c b → (l c).val < (l b).val)) := by
      simp only [linearExtensions, mem_filter, mem_univ, true_and, Fin.lt_def]
      constructor
      · intro h; exact ⟨h _ _, h _ _, h _ _, h _ _, h _ _, h _ _⟩
      · rintro ⟨g1, g2, g3, g4, g5, g6⟩ u v h
        obtain ⟨hu, hv⟩ := hP u v h
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
          first | exact absurd h (irr _) | exact g1 h | exact g2 h | exact g3 h | exact g4 h | exact g5 h | exact g6 h
    rw [hk, kk_wt _ _ _ _ _ _ h1 h2 h3]
    simp only [hm]
  -- normalise
  obtain ⟨l0, hl0⟩ := linearExtensions_nonempty P
  have ks : 0 < ∑ i, k i := by
    refine lt_of_le_of_ne (sum_nonneg fun i _ => k0 i) fun h => ?_
    have h1 := (sum_eq_zero_iff_of_nonneg fun i _ => k0 i).1 h.symm
    have h2 := hwt l0
    rw [ite_eq_left hl0] at h2
    unfold wt at h2
    simp [h1] at h2
  set s := ∑ i, k i
  have hE : ∀ S, E n (adjW G) (fun i => k i / s) a b c S = s⁻¹ * ∑ l ∈ linearExtensions P, 1 * cf (adjW G) (fun v => (l v).val) S := by
    intro S
    unfold E
    rw [mul_sum, ← sum_filter_add_sum_filter_not univ (· ∈ linearExtensions P), sum_eq_zero (s := univ.filter (¬ · ∈ linearExtensions P)), add_zero,
      filter_mem_eq_inter, univ_inter]
    · refine sum_congr rfl fun l hl => ?_
      have := hwt l
      rw [ite_eq_left hl] at this
      have e : wt (fun i => k i / s) (l a).val (l b).val (l c).val = s⁻¹ * wt k (l a).val (l b).val (l c).val := by
        unfold wt; simp only [mul_add, mul_ite, mul_zero, div_eq_inv_mul]
      unfold term
      rw [e, this]; ring
    · intro l hl
      have hl := (mem_filter.1 hl).2
      have := hwt l
      rw [ite_eq_right hl] at this
      have e : wt (fun i => k i / s) (l a).val (l b).val (l c).val = s⁻¹ * wt k (l a).val (l b).val (l c).val := by
        unfold wt; simp only [mul_add, mul_ite, mul_zero, div_eq_inv_mul]
      unfold term
      rw [e, this]; ring
  have hcard : (0 : ℝ) < (linearExtensions P).card := by exact_mod_cast card_pos.2 ⟨l0, hl0⟩
  have hst := E_stable (w := adjW G) (n := n) (l := fun i => k i / s) (Fintype.card_fin n) (adjW_symm G) (fun i => div_nonneg (k0 i) ks.le)
    (by rw [← sum_div, div_self ks.ne']) hab hac hbc univ
  rw [average_eq_ev, div_eq_zero_iff] at hz
  have hz := hz.resolve_right (by exact_mod_cast hcard.ne')
  refine real_of_stable hst ?_
  have : (fun S => E n (adjW G) (fun i => k i / s) a b c S) = fun S => ∑ t ∈ ({()} : Finset Unit), s⁻¹ * ∑ l ∈ linearExtensions P, 1 * cf (adjW G) (fun v => (l v).val) S := by
    funext S; rw [hE]; simp
  rw [show E n (adjW G) (fun i => k i / s) a b c = _ from this,
    evC_sum ({()} : Finset Unit) (fun _ => s⁻¹) (fun _ S => ∑ l ∈ linearExtensions P, 1 * cf (adjW G) (fun v => (l v).val) S), sum_singleton, hz, mul_zero]

/-- **Theorem 1(a).** If at most three elements of `P` are comparable to another element, then for every graph
the average over the linear extensions of `P` has only real roots. -/
theorem at_most_three (G : SimpleGraph (Fin n)) (P : PartialOrder (Fin n)) (h : ∃ T : Finset (Fin n), T.card ≤ 3 ∧ ∀ v, Marked P v → v ∈ T)
    (z : ℂ) (hz : average G P z = 0) : z.im = 0 := by
  obtain ⟨T, hT, hm⟩ := h
  by_cases hn : 3 ≤ n
  · obtain ⟨T', h1, _, h2⟩ := exists_subsuperset_card_eq (subset_univ T) hT (by simpa using hn)
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.1 h2
    refine three_marks G P hab hac hbc (fun u v huv => ⟨?_, ?_⟩) z hz
    · have := h1 (hm u ⟨v, Or.inr huv⟩); simpa using this
    · have := h1 (hm v ⟨u, Or.inl huv⟩); simpa using this
  · -- at most two vertices: the determinant doesn't depend on the labelling
    obtain ⟨l0, hl0⟩ := linearExtensions_nonempty P
    have hc : (0 : ℝ) < (linearExtensions P).card := by exact_mod_cast card_pos.2 ⟨l0, hl0⟩
    have key : ∀ l : Equiv.Perm (Fin n), ∀ S, cf (adjW G) (fun v => (l v).val) S = cf (adjW G) (fun v => v.val) S := by
      intro l S
      refine cf_sign _ _ (fun v => if v.val = 0 then 1 else sgn (l ⟨0, by have := v.2; omega⟩).val (l v).val) (fun v => ?_) (fun u v => ?_) S
      · by_cases hv : v.val = 0
        · simp [hv]
        · have : (l ⟨0, by have := v.2; omega⟩).val ≠ (l v).val := fun e => hv (by have := l.injective (Fin.ext e); rw [← this])
          simp only [hv, ite_false]; unfold sgn; split_ifs <;> first | omega | norm_num
      · have hu := u.2; have hv := v.2
        by_cases h0 : u.val = 0
        · by_cases h1 : v.val = 0
          · have : u = v := Fin.ext (by omega)
            subst this; simp [sgn]
          · have e : u = ⟨0, by omega⟩ := Fin.ext h0
            have : v.val = 1 := by omega
            rw [← e]; simp [h0, this, sgn]
        · by_cases h1 : v.val = 0
          · have e : v = ⟨0, by omega⟩ := Fin.ext h1
            have : u.val = 1 := by omega
            rw [← e, sgn_swap (l v).val]; simp [h1, this, sgn]
          · have : u = v := Fin.ext (by omega)
            subst this; simp [sgn]
    rw [average_eq_ev, div_eq_zero_iff] at hz
    have hz := hz.resolve_right (by exact_mod_cast hc.ne')
    refine real_of_stable (stable_cf (adjW_symm G) (fun v => v.val) univ) ?_
    have hz' := hz
    simp only [key] at hz'
    rw [evC_sum (linearExtensions P) (fun _ => 1) (fun _ => cf (adjW G) fun v => v.val), sum_const, nsmul_eq_mul] at hz'
    refine (mul_eq_zero.1 hz').resolve_left (by exact_mod_cast hc.ne') |> fun h => by simpa using h

end Schubr
