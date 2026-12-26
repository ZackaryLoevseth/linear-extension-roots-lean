module

public import Schubr.Marks

/-! # Three marks: the averaged polynomial is stable for every grid size -/

@[expose] public section

open Finset Polynomial

namespace Schubr

variable {V : Type*} [DecidableEq V] [Fintype V] {w : V → V → ℝ} {N : ℕ}

omit [DecidableEq V] [Fintype V] in
theorem iW_diag (x : V → ℕ) (v : V) : iW w x v v = 0 := by simp [iW, sgn]

theorem cf_single (x : V → ℕ) (v : V) : cf w x {v} = 0 := by
  unfold cf
  rw [Matrix.det_eq_zero_of_row_eq_zero v fun u => ?_, Complex.zero_re]
  by_cases h : u = v
  · subst h; simp [res, iW_diag]
  · simp [res, h, Ne.symm h]

theorem cf_pair (hw : ∀ u v, w u v = w v u) (x : V → ℕ) {u v : V} (huv : u ≠ v) :
    cf w x {u, v} = -(w u v * sgn (x u) (x v)) ^ 2 := by
  have h : (res (iW w x) {u, v}).det = ((-(w u v * sgn (x u) (x v)) ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.det_apply', sum_eq_single (Equiv.swap u v)]
    · rw [Equiv.Perm.sign_swap huv, ← mul_prod_erase univ _ (mem_univ u), ← mul_prod_erase (univ.erase u) _ (mem_erase.2 ⟨huv.symm, mem_univ v⟩),
        prod_eq_one]
      · rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
        simp only [res, mem_insert, mem_singleton, true_or, or_true, and_self, ite_true, iW]
        rw [sgn_swap (x u) (x v), hw v u]
        push_cast
        linear_combination (w u v * sgn (x u) (x v) : ℂ) ^ 2 * Complex.I_sq
      · intro y hy
        have h1 : y ≠ v := (mem_erase.1 hy).1
        have h2 : y ≠ u := (mem_erase.1 (mem_erase.1 hy).2).1
        rw [Equiv.swap_apply_of_ne_of_ne h2 h1]; simp [res, h1, h2]
    · intro σ _ hσ
      rw [prod_eq_zero_iff.2, mul_zero]
      by_contra hn
      push Not at hn
      have hn' : ∀ y, res (iW w x) {u, v} (σ y) y ≠ 0 := fun y => hn y (mem_univ y)
      have key : ∀ y, (y = u ∨ y = v) → (σ y = u ∨ σ y = v) ∧ σ y ≠ y := by
        intro y hy
        constructor
        · by_contra h
          refine hn' y ?_
          have : σ y ≠ y := fun e => h (by rw [e]; exact hy)
          simp only [res, mem_insert, mem_singleton, h, false_and, ite_false, this]
        · intro e
          refine hn' y ?_
          rw [show res (iW w x) {u, v} (σ y) y = res (iW w x) {u, v} y y by rw [e]]; simp [res, hy, iW_diag]
      have k1 : σ u = v := ((key u (Or.inl rfl)).1.resolve_left (key u (Or.inl rfl)).2)
      have k2 : σ v = u := ((key v (Or.inr rfl)).1.resolve_right (key v (Or.inr rfl)).2)
      apply hσ
      ext y
      by_cases h1 : y = u
      · rw [h1, k1, Equiv.swap_apply_left]
      by_cases h2 : y = v
      · rw [h2, k2, Equiv.swap_apply_right]
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      by_contra h
      exact hn' y (by simp [res, h1, h2, h])
    · intro h; exact absurd (mem_univ _) h
  unfold cf; rw [h, Complex.ofReal_re]

theorem wt_ne {l : Fin 6 → ℝ} {i j k : ℕ} (h : wt l i j k ≠ 0) : i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  by_contra hn
  apply h; unfold wt
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega)]; ring

section
variable [NeZero N] {l : Fin 6 → ℝ} {a b c : V}

theorem C_empty (hZ : 0 < T3 N (wt l)) (M : Finset V) : C w M a b (nu N l) ∅ = 1 := by
  unfold C; simp only [m_empty, mul_one]; exact nu_sum hZ

theorem C_single (M : Finset V) (v : V) : C w M a b (nu N l) {v} = 0 := by
  unfold C m; simp [cf_single]

theorem C_pair (hw : ∀ u v, w u v = w v u) (h0 : ∀ u v, u ≠ v → w u v ≠ 0) (hl : ∀ i, 0 ≤ l i) (hZ : 0 < T3 N (wt l))
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (u v : V) (huv : u ≠ v) : C w {a, b, c} a b (nu N l) {u, v} ≠ 0 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  have neg : ∀ x : V → ℕ, cf w x {u, v} ≤ 0 := fun x => by rw [cf_pair hw x huv]; exact neg_nonpos.2 (sq_nonneg _)
  have mneg : ∀ p : V → Fin N, m w {a, b, c} p {u, v} ≤ 0 := fun p =>
    div_nonpos_of_nonpos_of_nonneg (sum_nonpos fun x _ => neg _) (by positivity)
  obtain ⟨s, hs⟩ : ∃ s : Fin N × Fin N × Fin N, wt l s.1 s.2.1 s.2.2 ≠ 0 := by
    by_contra h
    push Not at h
    rw [T3_fin] at hZ
    simp [h] at hZ
  have hd := wt_ne hs
  have hν : 0 < nu N l s := lt_of_le_of_ne (nu_nonneg hl s) (Ne.symm (div_ne_zero hs hZ.ne'))
  suffices m w {a, b, c} (pos a b s) {u, v} < 0 by
    refine ne_of_lt (sum_neg' (fun t _ => mul_nonpos_of_nonneg_of_nonpos (nu_nonneg hl t) (mneg _)) ⟨s, mem_univ s, ?_⟩)
    exact mul_neg_of_pos_of_neg hν this
  refine div_neg_of_neg_of_pos ?_ (by positivity)
  obtain ⟨x, hx⟩ : ∃ x : V → Fin N, (ov {a, b, c} (pos a b s) x u).val ≠ (ov {a, b, c} (pos a b s) x v).val := by
    have hN2 : ∀ y : Fin N, ∃ y' : Fin N, y' ≠ y := by
      intro y
      by_cases h : s.1 = y
      · exact ⟨s.2.1, fun e => hd.1 (by rw [h, e])⟩
      · exact ⟨s.1, h⟩
    by_cases hu : u ∈ ({a, b, c} : Finset V)
    · by_cases hv : v ∈ ({a, b, c} : Finset V)
      · refine ⟨0, ?_⟩
        unfold ov
        rw [ite_eq_left hu, ite_eq_left hv]
        simp only [mem_insert, mem_singleton] at hu hv
        obtain ⟨d1, d2, d3⟩ := hd
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
          simp_all [pos, Ne.symm, eq_comm]
      · obtain ⟨y, hy⟩ := hN2 (pos a b s u)
        refine ⟨fun _ => y, ?_⟩
        unfold ov
        rw [ite_eq_left hu, ite_eq_right hv]
        exact fun e => hy (Fin.ext e.symm)
    · obtain ⟨y, hy⟩ := hN2 (ov {a, b, c} (pos a b s) 0 v)
      refine ⟨Function.update 0 u y, ?_⟩
      have e1 : ov {a, b, c} (pos a b s) (Function.update 0 u y) u = y := by unfold ov; rw [ite_eq_right hu, Function.update_self]
      have e2 : ov {a, b, c} (pos a b s) (Function.update 0 u y) v = ov {a, b, c} (pos a b s) 0 v := by
        unfold ov; rw [Function.update_of_ne huv.symm]
      rw [e1, e2]
      exact fun e => hy (Fin.ext e)
  refine sum_neg' (fun t _ => neg _) ⟨x, mem_univ x, ?_⟩
  rw [cf_pair hw _ huv]
  have : sgn (ov {a, b, c} (pos a b s) x u).val (ov {a, b, c} (pos a b s) x v).val ≠ 0 := by
    unfold sgn; rcases lt_or_gt_of_ne hx with h | h
    · simp [h]
    · simp [h, h.not_gt]
  have := mul_ne_zero (h0 u v huv) this
  have : 0 < (w u v * sgn (ov {a, b, c} (pos a b s) x u).val (ov {a, b, c} (pos a b s) x v).val) ^ 2 := by positivity
  linarith

/-- if only the marks `u, v` occur in `U`, the average has independent positions -/
theorem C_drop (hw : ∀ u v, w u v = w v u) (hl : ∀ i, 0 ≤ l i) (hZ : 0 < T3 N (wt l)) {M U : Finset V} {u v : V} (huv : u ≠ v)
    (hU : ∀ y ∈ M, y ∈ U → y = u ∨ y = v) : Stable (C w M a b (nu N l)) U := by
  let d : Fin N × Fin N × Fin N → Finset V → ℝ := fun s => m w M (at1 N v (dd (pos a b s u) (pos a b s v)))
  have e : ∀ S ⊆ U, ∑ s, nu N l s * d s S = C w M a b (nu N l) S := fun S hS =>
    sum_congr rfl fun s _ => by rw [pair_dist hw huv (fun y h1 h2 => hU y h1 (hS h2)) (pos a b s)]
  have ag : ∀ s, ∀ S : Finset V, v ∉ S → d s S = m w M (0 : V → Fin N) S := fun s S hS => m_local fun y _ hy => by
    unfold at1; rw [ite_eq_right fun e => hS (by rw [← e]; exact hy)]; rfl
  by_cases hv : v ∈ U
  · exact (stable_mix univ (nu N l) (fun s _ => nu_nonneg hl s) (nu_sum hZ) d (m w M 0) hv (fun s _ => m_stable' hw _ _ _)
      (m_stable' hw _ _ _) fun s _ S hS => ag s S fun h => notMem_erase v U (hS h)).congr e
  · refine (m_stable' hw M (0 : V → Fin N) U).congr fun S hS => ?_
    rw [← e S hS, sum_congr rfl fun s _ => by rw [ag s S fun h => hv (hS h)], ← sum_mul, nu_sum hZ, one_mul]

theorem C_stable_ne (hw : ∀ u v, w u v = w v u) (h0 : ∀ u v, u ≠ v → w u v ≠ 0) (hl : ∀ i, 0 ≤ l i) (hs : ∑ i, l i = 1)
    (hZ : 0 < T3 N (wt l)) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (U : Finset V) :
    Stable (C w {a, b, c} a b (nu N l)) U := by
  induction U using Finset.strongInduction with
  | H U ih =>
    by_cases ha : a ∈ U
    · by_cases hb : b ∈ U
      · by_cases hc : c ∈ U
        · have hR : Rayleigh (C w {a, b, c} a b (nu N l)) U := by
            refine propagate (C_empty hZ _) (C_single _) (C_pair hw h0 hl hZ hab hac hbc)
              (fun k hk => ih _ (erase_ssubset hk)) ha hb hab fun x => ?_
            obtain ⟨W, hW⟩ : ∃ W, W = ((U.erase a).erase b).erase c := ⟨_, rfl⟩
            have e : (U.erase a).erase b = insert c W := by
              rw [hW, insert_erase]; simp [hc, hac.symm, hbc.symm]
            rw [e]
            exact marks_pair hw hl hs hZ hab hac hbc (by rw [hW]; simp) (by rw [hW]; simp) (by rw [hW]; simp) x
          refine (stable_or_zero U _ hR).resolve_right fun h => ?_
          have := h ∅ (empty_subset _)
          rw [C_empty hZ] at this; exact one_ne_zero this
        · refine C_drop hw hl hZ hab fun y hy hyU => ?_
          simp only [mem_insert, mem_singleton] at hy
          rcases hy with h | h | h
          exacts [Or.inl h, Or.inr h, absurd (h ▸ hyU) hc]
      · refine C_drop hw hl hZ hac fun y hy hyU => ?_
        simp only [mem_insert, mem_singleton] at hy
        rcases hy with h | h | h
        exacts [Or.inl h, absurd (h ▸ hyU) hb, Or.inr h]
    · refine C_drop hw hl hZ hbc fun y hy hyU => ?_
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with h | h | h
      exacts [absurd (h ▸ hyU) ha, Or.inl h, Or.inr h]

theorem continuous_cf (x : V → ℕ) (S : Finset V) : Continuous fun e : ℝ => cf (fun u v => w u v + e) x S := by
  unfold cf
  have h : ∀ u v, Continuous fun e : ℝ => res (iW (fun u v => w u v + e) x) S u v := by
    intro u v
    simp only [res]
    split_ifs
    · unfold iW; fun_prop
    · exact continuous_const
    · exact continuous_const
  simp only [Matrix.det_apply']
  fun_prop

/-- **Rayleigh differences for all weights.** -/
theorem C_rayleigh (hw : ∀ u v, w u v = w v u) (hl : ∀ i, 0 ≤ l i) (hs : ∑ i, l i = 1)
    (hZ : 0 < T3 N (wt l)) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (U : Finset V) :
    Rayleigh (C w {a, b, c} a b (nu N l)) U := by
  intro i hi j hj hij x
  let q : ℝ[X] := ∏ u : V, ∏ v : V, (Polynomial.C (w u v) + X)
  have hq : q ≠ 0 := prod_ne_zero_iff.2 fun u _ => prod_ne_zero_iff.2 fun v _ => by rw [add_comm]; exact X_add_C_ne_zero _
  have hc : ∀ S, Continuous fun e : ℝ => C (fun u v => w u v + e) {a, b, c} a b (nu N l) S := by
    intro S; unfold C m
    have := fun x : V → ℕ => continuous_cf (w := w) x S
    fun_prop
  have hF : Continuous fun e : ℝ => Dl (C (fun u v => w u v + e) {a, b, c} a b (nu N l)) ((U.erase i).erase j) i j x := by
    unfold Dl ev sh; fun_prop
  have := nonneg_generic hq hF fun e _ hne => by
    refine (C_stable_ne (w := fun u v => w u v + e) (fun u v => by rw [hw u v]) (fun u v _ h => hne ?_) hl hs hZ hab hac hbc U).rayleigh i hi j hj hij x
    simp only [q, eval_prod, eval_add, eval_C, eval_X]
    exact prod_eq_zero (mem_univ u) (prod_eq_zero (mem_univ v) h)
  simpa using this

end

end Schubr
