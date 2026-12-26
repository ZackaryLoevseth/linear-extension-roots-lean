module

public import Schubr.Multiaffine
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! # Principal minors, and the determinant of `diag z + i W` as a multiaffine polynomial -/

@[expose] public section

open Finset Matrix

namespace Schubr

variable {V : Type*} [DecidableEq V] [Fintype V]

section
variable {R : Type*} [CommRing R]

/-- the block of `A` on `S`, completed by the identity -/
def res (A : Matrix V V R) (S : Finset V) : Matrix V V R :=
  fun u v => if u ∈ S ∧ v ∈ S then A u v else if u = v then 1 else 0

theorem res_empty (A : Matrix V V R) : res A ∅ = 1 := by ext u v; simp [res, Matrix.one_apply]

theorem res_univ (A : Matrix V V R) : res A univ = A := by ext u v; simp [res]

theorem det_step (A : Matrix V V R) (z : V → R) {U K : Finset V} {k : V} (hk : k ∈ U) (hkK : k ∉ K) :
    (res (diagonal (fun v => if v ∈ insert k K then z v else 0) + A) U).det
      = z k * (res (diagonal (fun v => if v ∈ K then z v else 0) + A) (U.erase k)).det
        + (res (diagonal (fun v => if v ∈ K then z v else 0) + A) U).det := by
  set M := res (diagonal (fun v => if v ∈ K then z v else 0) + A) U with hM
  have h1 : res (diagonal (fun v => if v ∈ insert k K then z v else 0) + A) U
      = updateRow M k (z k • Pi.single k (1 : R) + M k) := by
    ext u v
    by_cases hu : u = k
    · subst hu
      rw [updateRow_self]
      simp only [hM, res, hk, true_and, Pi.add_apply, Pi.smul_apply, Matrix.add_apply, diagonal_apply, smul_eq_mul]
      by_cases hv : u = v
      · subst hv; simp [hk, hkK]
      · simp [hv, Pi.single_apply, Ne.symm hv]
    · rw [updateRow_ne hu]
      simp only [hM, res, Matrix.add_apply, diagonal_apply, mem_insert, hu, false_or]
  have h2 : (updateRow M k (Pi.single k (1 : R))).det
      = (res (diagonal (fun v => if v ∈ K then z v else 0) + A) (U.erase k)).det := by
    refine det_eq_of_forall_row_eq_smul_add_const (fun u => if u = k then 0 else M u k) k (by simp) fun u v => ?_
    by_cases hu : u = k
    · subst hu
      rw [updateRow_self]
      simp [res, Pi.single_apply, eq_comm]
    · rw [updateRow_ne hu]
      by_cases hv : v = k
      · subst hv
        simp [res, hu]
      · simp [hM, res, hu, hv, Ne.symm hv]
  rw [h1, det_updateRow_add, updateRow_eq_self, det_updateRow_smul, h2]

/-- `det (diag z + A)` on `U` as a sum over principal minors -/
theorem det_eq_ev (A : Matrix V V R) (z : V → R) (K : Finset V) : ∀ U, K ⊆ U →
    (res (diagonal (fun v => if v ∈ K then z v else 0) + A) U).det
      = ev (fun S => (res A (S ∪ U \ K)).det) K z := by
  induction K using Finset.induction_on with
  | empty =>
    intro U _
    rw [ev_empty]; simp
  | insert k K hk ih =>
    intro U hU
    have hkU : k ∈ U := hU (mem_insert_self _ _)
    have hKU : K ⊆ U := fun v hv => hU (mem_insert_of_mem hv)
    rw [det_step A z hkU hk, ev_insert _ hk, ih U hKU, ih (U.erase k) fun v hv => mem_erase.2 ⟨fun e => hk (e ▸ hv), hKU hv⟩]
    congr 1
    · congr 1
      refine ev_congr (fun S _ => ?_) fun _ _ => rfl
      congr 3; ext v; simp only [mem_union, mem_sdiff, mem_erase, mem_insert]; tauto
    · refine ev_congr (fun S _ => ?_) fun _ _ => rfl
      simp only [sh]
      congr 2; ext v
      simp only [mem_union, mem_sdiff, mem_insert]
      by_cases hv : v = k
      · subst hv; simp [hkU, hk]
      · simp [hv]

theorem det_res (A : Matrix V V R) (z : V → R) (U : Finset V) :
    (res (diagonal z + A) U).det = ev (fun S => (res A S).det) U z := by
  have h := det_eq_ev A z U U subset_rfl
  have e : (fun S => (res A (S ∪ U \ U)).det) = fun S => (res A S).det := by
    funext S; rw [Finset.sdiff_self, Finset.union_empty]
  rw [e] at h
  rw [← h]
  congr 1; ext u v
  simp only [res]
  by_cases huv : u ∈ U ∧ v ∈ U
  · simp [huv, diagonal_apply]
  · simp [huv]

end

/-- `1` if `a < b`, `-1` if `b < a`, `0` if equal -/
def sgn (a b : ℕ) : ℝ := if a < b then 1 else if b < a then -1 else 0

/-- `i W` for positions `x` and weights `w` -/
noncomputable def iW (w : V → V → ℝ) (x : V → ℕ) : Matrix V V ℂ :=
  fun u v => Complex.I * ((w u v * sgn (x u) (x v) : ℝ) : ℂ)

/-- the coefficients: principal minors of `i W` -/
noncomputable def cf (w : V → V → ℝ) (x : V → ℕ) (S : Finset V) : ℝ := (res (iW w x) S).det.re

omit [DecidableEq V] [Fintype V] in
theorem sgn_swap (a b : ℕ) : sgn b a = -sgn a b := by
  unfold sgn; rcases lt_trichotomy a b with h | h | h
  · simp [h, h.not_gt]
  · simp [h]
  · simp [h, h.not_gt]

variable {w : V → V → ℝ}

omit [DecidableEq V] [Fintype V] in
theorem iW_conj (hw : ∀ u v, w u v = w v u) (x : V → ℕ) (u v : V) :
    (starRingEnd ℂ) (iW w x u v) = iW w x v u := by
  unfold iW; rw [map_mul, Complex.conj_I, Complex.conj_ofReal, sgn_swap, hw u v]; push_cast; ring

theorem cf_ofReal (hw : ∀ u v, w u v = w v u) (x : V → ℕ) (S : Finset V) :
    ((cf w x S : ℝ) : ℂ) = (res (iW w x) S).det := by
  have h : (starRingEnd ℂ) (res (iW w x) S).det = (res (iW w x) S).det := by
    rw [RingHom.map_det, ← det_transpose]
    congr 1; ext u v
    simp only [transpose_apply, RingHom.mapMatrix_apply, map_apply, res]
    by_cases h : u ∈ S ∧ v ∈ S
    · rw [ite_eq_left h, ite_eq_left h.symm, iW_conj hw]
    · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm]
      by_cases e : u = v
      · simp [e]
      · simp [e, Ne.symm e]
  exact Complex.conj_eq_iff_re.1 h

theorem evC_cf (hw : ∀ u v, w u v = w v u) (x : V → ℕ) (U : Finset V) (z : V → ℂ) :
    evC (cf w x) U z = (res (diagonal z + iW w x) U).det := by
  rw [det_res]; unfold evC; simp only [cf_ofReal hw]

/-- fixed positions give a stable polynomial -/
theorem stable_cf (hw : ∀ u v, w u v = w v u) (x : V → ℕ) (U : Finset V) : Stable (cf w x) U := by
  intro z hz
  rw [evC_cf hw]
  intro h0
  obtain ⟨y, hy, hMy⟩ := exists_mulVec_eq_zero_iff.2 h0
  -- the quadratic form splits into a part with positive imaginary part and a real part
  set M := res (diagonal z + iW w x) U
  have h1 : ∑ u, (starRingEnd ℂ) (y u) * (M *ᵥ y) u = 0 := by rw [hMy]; simp
  let d : V → ℂ := fun v => if v ∈ U then z v else 1
  let H : Matrix V V ℂ := fun u v => if u ∈ U ∧ v ∈ U then iW w x u v else 0
  have hsplit : M = diagonal d + H := by
    ext u v
    rw [Matrix.add_apply]
    simp only [M, res, Matrix.add_apply, diagonal_apply, d, H]
    by_cases h : u ∈ U ∧ v ∈ U
    · simp only [h, and_self, ite_true]
    · simp only [h, ite_false, add_zero]
      by_cases e : u = v
      · subst e; have : u ∉ U := fun hh => h ⟨hh, hh⟩
        simp [this]
      · simp [e]
  have h2 : ∑ u, (starRingEnd ℂ) (y u) * (M *ᵥ y) u
      = ∑ u, d u * (Complex.normSq (y u) : ℝ) + ∑ u, ∑ v, (starRingEnd ℂ) (y u) * H u v * y v := by
    rw [hsplit, add_mulVec, ← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [Pi.add_apply, mulVec_diagonal, mul_add]
    congr 1
    · rw [← Complex.mul_conj]; ring
    · simp only [mulVec, dotProduct, mul_sum]; exact sum_congr rfl fun v _ => by ring
  have h3 : (∑ u, ∑ v, (starRingEnd ℂ) (y u) * H u v * y v).im = 0 := by
    rw [← Complex.conj_eq_iff_im, map_sum]
    rw [sum_comm (s := univ) (t := univ) (f := fun u v => (starRingEnd ℂ) (y u) * H u v * y v)]
    refine sum_congr rfl fun u _ => ?_
    rw [map_sum]
    refine sum_congr rfl fun v _ => ?_
    have : (starRingEnd ℂ) (H u v) = H v u := by
      simp only [H]; by_cases h : u ∈ U ∧ v ∈ U
      · rw [ite_eq_left h, ite_eq_left h.symm, iW_conj hw]
      · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm, map_zero]
    rw [map_mul, map_mul, Complex.conj_conj, this]; ring
  -- on `U` the imaginary part is positive; off `U` the vector vanishes
  have h4 : ∀ u ∉ U, y u = 0 := by
    intro u hu
    have := congrFun hMy u
    simp only [M, mulVec, dotProduct, res, hu, false_and, ite_false, Pi.zero_apply] at this
    simpa using this
  have h5 := congrArg Complex.im (h2.symm.trans h1)
  rw [Complex.add_im, h3, add_zero, Complex.im_sum, Complex.zero_im] at h5
  have h6 : ∀ u ∈ univ, (0 : ℝ) ≤ (d u * (Complex.normSq (y u) : ℝ)).im := fun u _ => by
    rw [Complex.im_mul_ofReal]
    refine mul_nonneg ?_ (Complex.normSq_nonneg _)
    simp only [d]; split_ifs
    · exact (hz u).le
    · simp
  have h7 := (sum_eq_zero_iff_of_nonneg h6).1 h5
  apply hy; funext u
  by_cases hu : u ∈ U
  · have := h7 u (mem_univ u)
    rw [Complex.im_mul_ofReal] at this
    simp only [d, hu, ite_true] at this
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (hz u).ne'
    · exact Complex.normSq_eq_zero.1 h
  · exact h4 u hu

/-- only the positions on `S` matter -/
theorem cf_local {x y : V → ℕ} {S : Finset V} (h : ∀ v ∈ S, x v = y v) : cf w x S = cf w y S := by
  unfold cf; congr 2; ext u v
  simp only [res]
  by_cases huv : u ∈ S ∧ v ∈ S
  · simp only [huv, and_self, ite_true, iW, h u huv.1, h v huv.2]
  · simp [huv]

theorem cf_empty (x : V → ℕ) : cf w x ∅ = 1 := by unfold cf; rw [res_empty]; simp

end Schubr
