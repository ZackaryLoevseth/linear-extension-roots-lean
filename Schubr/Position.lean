module

public import Schubr.Minor
public import Mathlib.Algebra.BigOperators.Field

/-! # Random positions on a grid: fixed positions for the vertices in `M`, uniform ones for the others -/

@[expose] public section

open Finset Matrix

namespace Schubr

variable {V : Type*} [DecidableEq V]

theorem ev_sum {R ι : Type*} [CommRing R] (T : Finset ι) (μ : ι → R) (d : ι → Finset V → R) (U : Finset V) (z : V → R) :
    ev (fun S => ∑ t ∈ T, μ t * d t S) U z = ∑ t ∈ T, μ t * ev (d t) U z := by
  unfold ev
  simp_rw [mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem evC_sum {ι : Type*} (T : Finset ι) (μ : ι → ℝ) (d : ι → Finset V → ℝ) (U : Finset V) (z : V → ℂ) :
    evC (fun S => ∑ t ∈ T, μ t * d t S) U z = ∑ t ∈ T, (μ t : ℂ) * evC (d t) U z := by
  unfold evC
  rw [← ev_sum]; push_cast; rfl

theorem Stable.congr {c d : Finset V → ℝ} {U : Finset V} (h : Stable c U) (e : ∀ S ⊆ U, c S = d S) : Stable d U :=
  fun z hz => by rw [← evC_congr e fun _ _ => rfl]; exact h z hz

/-- mixtures that only differ in terms with `j` -/
theorem stable_mix {ι : Type*} (T : Finset ι) (μ : ι → ℝ) (h0 : ∀ t ∈ T, 0 ≤ μ t) (h1 : ∑ t ∈ T, μ t = 1)
    (d : ι → Finset V → ℝ) (d0 : Finset V → ℝ) {U : Finset V} {j : V} (hj : j ∈ U)
    (hs : ∀ t ∈ T, Stable (d t) U) (hd : Stable d0 (U.erase j))
    (ag : ∀ t ∈ T, ∀ S ⊆ U.erase j, d t S = d0 S) : Stable (fun S => ∑ t ∈ T, μ t * d t S) U := by
  obtain ⟨W, hW⟩ : ∃ W, W = U.erase j := ⟨_, rfl⟩
  have hU : U = insert j W := by rw [hW, insert_erase hj]
  have hjW : j ∉ W := hW ▸ notMem_erase _ _
  rw [← hW] at hd ag
  subst hU
  intro z hz h
  set A := evC d0 W z with hA
  have A0 : A ≠ 0 := hd z hz
  have e1 : ∀ t ∈ T, ∀ y, evC (d t) (insert j W) (Function.update z j y) = y * A + evC (sh j (d t)) W z := by
    intro t ht y
    have hz' : ∀ v ∈ W, Function.update z j y v = z v := fun v hv =>
      Function.update_of_ne (fun e => hjW (by rw [← e]; exact hv)) _ _
    rw [evC_insert _ hjW, Function.update_self, evC_congr (ag t ht) hz', evC_congr (fun _ _ => rfl) hz']
  have e2 : ∀ t ∈ T, 0 ≤ (evC (sh j (d t)) W z / A).im := by
    intro t ht
    by_contra hn
    push Not at hn
    refine hs t ht (Function.update z j (-(evC (sh j (d t)) W z / A))) (fun v => ?_) ?_
    · by_cases hv : v = j
      · subst hv; rw [Function.update_self, Complex.neg_im]; linarith
      · rw [Function.update_of_ne hv]; exact hz v
    · rw [e1 t ht]; field_simp; ring
  rw [evC_sum] at h
  have e3 : ∀ t ∈ T, (μ t : ℂ) * evC (d t) (insert j W) z = A * ((μ t : ℂ) * z j + μ t * (evC (sh j (d t)) W z / A)) := by
    intro t ht
    have := e1 t ht (z j)
    rw [Function.update_eq_self] at this
    rw [this]; field_simp
  rw [sum_congr rfl e3, ← mul_sum, sum_add_distrib, ← sum_mul] at h
  have h2 := (mul_eq_zero.1 h).resolve_left A0
  have h3 : (∑ t ∈ T, (μ t : ℂ)) = 1 := by rw [← Complex.ofReal_sum, h1, Complex.ofReal_one]
  rw [h3, one_mul] at h2
  have h4 := congrArg Complex.im h2
  rw [Complex.add_im, Complex.im_sum, Complex.zero_im] at h4
  have h5 : 0 ≤ ∑ t ∈ T, ((μ t : ℂ) * (evC (sh j (d t)) W z / A)).im := sum_nonneg fun t ht => by
    rw [Complex.im_ofReal_mul]; exact mul_nonneg (h0 t ht) (e2 t ht)
  have := hz j
  linarith

variable [Fintype V] {w : V → V → ℝ} {N : ℕ}

theorem cf_sign (x y : V → ℕ) (ε : V → ℝ) (hε : ∀ v, ε v * ε v = 1)
    (h : ∀ u v, sgn (y u) (y v) = ε u * ε v * sgn (x u) (x v)) (S : Finset V) : cf w y S = cf w x S := by
  unfold cf
  congr 1
  have e : res (iW w y) S = diagonal (fun v => if v ∈ S then (ε v : ℂ) else 1) * res (iW w x) S
      * diagonal (fun v => if v ∈ S then (ε v : ℂ) else 1) := by
    ext u v
    rw [mul_diagonal, diagonal_mul]
    simp only [res]
    by_cases huv : u ∈ S ∧ v ∈ S
    · simp only [huv, and_self, ite_true, iW, h]; push_cast; ring
    · simp only [huv, ite_false]
      by_cases e : u = v
      · subst e; have : u ∉ S := fun hh => huv ⟨hh, hh⟩
        simp [this]
      · simp [e]
  rw [e, det_mul, det_mul, det_diagonal]
  have : (∏ v, if v ∈ S then (ε v : ℂ) else 1) * (∏ v, if v ∈ S then (ε v : ℂ) else 1) = 1 := by
    rw [← prod_mul_distrib]
    refine prod_eq_one fun v _ => ?_
    split_ifs
    · exact_mod_cast hε v
    · ring
  rw [mul_right_comm, this, one_mul]

theorem cf_rot [NeZero N] (x : V → Fin N) (r : Fin N) (S : Finset V) :
    cf w (fun v => (x v + r).val) S = cf w (fun v => (x v).val) S := by
  refine cf_sign _ _ (fun v => if (x v).val + r.val < N then 1 else -1) (fun v => by split_ifs <;> norm_num) (fun u v => ?_) S
  have e : ∀ y : Fin N, (y + r).val = if y.val + r.val < N then y.val + r.val else y.val + r.val - N := by
    intro y
    rw [Fin.val_add]
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by have := y.2; have := r.2; omega)]
  simp only [e]
  have hu := (x u).2; have hv := (x v).2; have hr := r.2
  unfold sgn
  split_ifs <;> first | omega | norm_num

theorem cf_refl (hw : ∀ u v, w u v = w v u) (x : V → Fin N) (S : Finset V) :
    cf w (fun v => ((x v).rev).val) S = cf w (fun v => (x v).val) S := by
  unfold cf
  congr 1
  rw [← det_transpose]
  congr 1; ext u v
  simp only [transpose_apply, res]
  have : iW w (fun v => ((x v).rev).val) v u = iW w (fun v => (x v).val) u v := by
    unfold iW
    rw [hw v u]
    congr 3
    simp only [Fin.val_rev]
    have hu := (x u).2; have hv := (x v).2
    unfold sgn
    split_ifs <;> first | omega | rfl
  rw [this]
  by_cases huv : u ∈ S ∧ v ∈ S
  · simp [huv]
  · rw [ite_eq_right huv, ite_eq_right fun h => huv h.symm]; simp [eq_comm]

/-- fixed positions `p` on `M`, the others from `x` -/
def ov (M : Finset V) (p x : V → Fin N) : V → Fin N := fun v => if v ∈ M then p v else x v

/-- the mean minor with the positions of `M` fixed -/
noncomputable def m (w : V → V → ℝ) (M : Finset V) (p : V → Fin N) (S : Finset V) : ℝ :=
  (∑ x : V → Fin N, cf w (fun v => (ov M p x v).val) S) / (N : ℝ) ^ Fintype.card V

theorem resample (j : V) (H : (V → Fin N) → ℝ) : ∑ x, ∑ t, H (Function.update x j t) = N * ∑ x, H x := by
  let e : (V → Fin N) × Fin N ≃ (V → Fin N) × Fin N :=
    { toFun := fun p => (Function.update p.1 j p.2, p.1 j)
      invFun := fun p => (Function.update p.1 j p.2, p.1 j)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  calc ∑ x, ∑ t, H (Function.update x j t) = ∑ p : (V → Fin N) × Fin N, H (e p).1 := by
        rw [Fintype.sum_prod_type]; rfl
    _ = ∑ p : (V → Fin N) × Fin N, H p.1 := Equiv.sum_comp e fun p => H p.1
    _ = _ := by rw [Fintype.sum_prod_type]; simp [mul_sum]

theorem m_step [NeZero N] {M : Finset V} {j : V} (hj : j ∉ M) (p : V → Fin N) (S : Finset V) :
    m w M p S = ∑ t : Fin N, (1 / (N : ℝ)) * m w (insert j M) (Function.update p j t) S := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have e1 : ∀ x t, ov (insert j M) (Function.update p j t) x = ov M p (Function.update x j t) := by
    intro x t; funext v; unfold ov
    by_cases hv : v = j
    · subst hv; simp [hj]
    · simp [hv]
  unfold m
  rw [← mul_sum, ← sum_div]
  simp only [e1]
  rw [sum_comm, resample j fun x => cf w (fun v => (ov M p x v).val) S]
  field_simp

theorem m_local {M S : Finset V} {p q : V → Fin N} (h : ∀ v ∈ M, v ∈ S → p v = q v) : m w M p S = m w M q S := by
  unfold m
  congr 1
  refine sum_congr rfl fun x _ => cf_local fun v hv => ?_
  unfold ov
  by_cases hM : v ∈ M
  · simp [hM, h v hM hv]
  · simp [hM]

theorem m_rot [NeZero N] (M : Finset V) (p : V → Fin N) (r : Fin N) (S : Finset V) :
    m w M (fun v => p v + r) S = m w M p S := by
  unfold m
  congr 1
  rw [← Equiv.sum_comp (Equiv.piCongrRight fun _ : V => Equiv.addRight r)]
  refine sum_congr rfl fun x _ => ?_
  rw [← cf_rot (ov M p x) r]
  congr 1; funext v; unfold ov
  by_cases hM : v ∈ M <;> simp [hM]

theorem m_refl (hw : ∀ u v, w u v = w v u) (M : Finset V) (p : V → Fin N) (S : Finset V) :
    m w M (fun v => (p v).rev) S = m w M p S := by
  unfold m
  congr 1
  rw [← Equiv.sum_comp (Equiv.piCongrRight fun _ : V => Fin.revPerm)]
  refine sum_congr rfl fun x _ => ?_
  rw [← cf_refl hw (ov M p x)]
  congr 1; funext v; unfold ov
  by_cases hM : v ∈ M <;> simp [hM]

theorem m_empty [NeZero N] (M : Finset V) (p : V → Fin N) : m w M p ∅ = 1 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  unfold m; simp [cf_empty, hN]

/-- independent positions give a stable polynomial -/
theorem m_stable [NeZero N] (hw : ∀ u v, w u v = w v u) (R : Finset V) : ∀ (p : V → Fin N) (U : Finset V),
    Stable (m w Rᶜ p) U := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  induction R using Finset.induction_on with
  | empty =>
    intro p U
    refine (stable_cf hw (fun v => (p v).val) U).congr fun S _ => ?_
    unfold m; simp [ov, hN]
  | insert j R hj ih =>
    intro p U
    have hj' : j ∉ (insert j R)ᶜ := by simp
    have e : insert j (insert j R)ᶜ = Rᶜ := by
      ext v; by_cases hv : v = j
      · subst hv; simp [hj]
      · simp [hv]
    have h1 : ∀ S, m w (insert j R)ᶜ p S = ∑ t : Fin N, (1 / (N : ℝ)) * m w Rᶜ (Function.update p j t) S := fun S => by
      rw [m_step hj', e]
    have ag : ∀ t : Fin N, ∀ S : Finset V, j ∉ S → m w Rᶜ (Function.update p j t) S = m w Rᶜ p S := fun t S hS =>
      m_local fun v _ hv => Function.update_of_ne (fun e => hS (by rw [← e]; exact hv)) _ _
    have hs1 : ∑ t : Fin N, 1 / (N : ℝ) = 1 := by simp [hN]
    by_cases hjU : j ∈ U
    · refine (stable_mix univ (fun _ => 1 / (N : ℝ)) (fun _ _ => by positivity) hs1 (fun t => m w Rᶜ (Function.update p j t))
        (m w Rᶜ p) hjU (fun t _ => ih _ _) (ih _ _) fun t _ S hS => ag t S fun h => notMem_erase j U (hS h)).congr
        fun S _ => (h1 S).symm
    · refine (ih p U).congr fun S hS => ?_
      rw [h1, sum_congr rfl fun t _ => by rw [ag t S fun h => hjU (hS h)], ← sum_mul, hs1, one_mul]

theorem m_stable' [NeZero N] (hw : ∀ u v, w u v = w v u) (M : Finset V) (p : V → Fin N) (U : Finset V) :
    Stable (m w M p) U := by
  have := m_stable (N := N) hw Mᶜ p U; rwa [compl_compl] at this

end Schubr
