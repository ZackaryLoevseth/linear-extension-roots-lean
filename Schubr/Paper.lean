module

public import Schubr.Main
public import Schubr.Positive

/-! # Theorem 2 as in the paper: a law on the order of the marks, then a uniform labelling -/

@[expose] public section

open Finset

namespace Schubr

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- the six orders `abc, acb, bac, bca, cab, cba` as permutations of `0, 1, 2` -/
def six : Fin 6 → Equiv.Perm (Fin 3) :=
  ![1, Equiv.swap 1 2, Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1, Equiv.swap 0 2]

theorem six_bij : Function.Bijective six := by decide

theorem mem_withOrder (m : Fin 3 ↪ V) (σ : Equiv.Perm (Fin 3)) (l : V ≃ Fin (Fintype.card V)) :
    l ∈ withOrder m σ ↔ l (m (σ 0)) < l (m (σ 1)) ∧ l (m (σ 1)) < l (m (σ 2)) := by
  simp [withOrder]

theorem card_withOrder (m : Fin 3 ↪ V) (σ : Equiv.Perm (Fin 3)) : (withOrder m σ).card = (withOrder m 1).card := by
  have h : ∀ i, σ.viaFintypeEmbedding m (m i) = m (σ i) := fun i => Equiv.Perm.viaFintypeEmbedding_apply_image σ m i
  have h' : ∀ i, (σ.viaFintypeEmbedding m).symm (m (σ i)) = m i := fun i => by rw [← h, Equiv.symm_apply_apply]
  refine card_bij' (fun l _ => (σ.viaFintypeEmbedding m).trans l) (fun l _ => (σ.viaFintypeEmbedding m).symm.trans l) ?_ ?_ ?_ ?_
  · intro l hl; rw [mem_withOrder] at hl ⊢; simpa [h] using hl
  · intro l hl; rw [mem_withOrder] at hl ⊢; simpa [h'] using hl
  · intro l _; ext v; simp
  · intro l _; ext v; simp

theorem withOrder_pos (m : Fin 3 ↪ V) : 0 < (withOrder m 1).card := by
  let l : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have h : ∀ i j, i ≠ j → (l (m i)).val ≠ (l (m j)).val := fun i j hij e => hij (m.injective (l.injective (Fin.ext e)))
  have h01 := h 0 1 (by decide); have h02 := h 0 2 (by decide); have h12 := h 1 2 (by decide)
  have : ∃ i, l ∈ withOrder m (six i) := by
    by_contra hc
    push Not at hc
    have g0 := hc 0; have g1 := hc 1; have g2 := hc 2; have g3 := hc 3; have g4 := hc 4; have g5 := hc 5
    simp only [mem_withOrder, Fin.lt_def] at g0 g1 g2 g3 g4 g5
    change ¬((l (m 0)).val < (l (m 1)).val ∧ (l (m 1)).val < (l (m 2)).val) at g0
    change ¬((l (m 0)).val < (l (m 2)).val ∧ (l (m 2)).val < (l (m 1)).val) at g1
    change ¬((l (m 1)).val < (l (m 0)).val ∧ (l (m 0)).val < (l (m 2)).val) at g2
    change ¬((l (m 1)).val < (l (m 2)).val ∧ (l (m 2)).val < (l (m 0)).val) at g3
    change ¬((l (m 2)).val < (l (m 0)).val ∧ (l (m 0)).val < (l (m 1)).val) at g4
    change ¬((l (m 2)).val < (l (m 1)).val ∧ (l (m 1)).val < (l (m 0)).val) at g5
    omega
  obtain ⟨i, hi⟩ := this
  rw [← card_withOrder m (six i)]
  exact card_pos.2 ⟨l, hi⟩

omit [DecidableEq V] in
theorem wt_six (m : Fin 3 ↪ V) (π : Equiv.Perm (Fin 3) → ℝ) (l : V ≃ Fin (Fintype.card V)) :
    wt (fun i => π (six i)) (l (m 0)).val (l (m 1)).val (l (m 2)).val
      = ∑ i, if l (m (six i 0)) < l (m (six i 1)) ∧ l (m (six i 1)) < l (m (six i 2)) then π (six i) else 0 := by
  rw [Fin.sum_univ_six]; rfl

theorem det_signed {w : V → V → ℝ} (hw : ∀ u v, w u v = w v u) (l : V ≃ Fin (Fintype.card V)) (z : V → ℂ) :
    (Matrix.diagonal z + Complex.I • signed w l).det = evC (cf w fun v => (l v).val) univ z := by
  rw [evC_cf hw, res_univ]
  congr 2; ext u v
  simp only [Matrix.smul_apply, smul_eq_mul, iW, signed, sgn, Fin.lt_def]
  split_ifs <;> simp

/-- `F` is a multiple of the polynomial of `E_stable` -/
theorem markedAverage_eq {w : V → V → ℝ} (hw : ∀ u v, w u v = w v u) (m : Fin 3 ↪ V) (π : Equiv.Perm (Fin 3) → ℝ) (z : V → ℂ) :
    markedAverage w m π z
      = evC (E (Fintype.card V) w (fun i => π (six i)) (m 0) (m 1) (m 2)) univ z / (withOrder m 1).card := by
  have h1 : evC (E (Fintype.card V) w (fun i => π (six i)) (m 0) (m 1) (m 2)) univ z
      = ∑ l : V ≃ Fin (Fintype.card V), (wt (fun i => π (six i)) (l (m 0)).val (l (m 1)).val (l (m 2)).val : ℂ)
          * (Matrix.diagonal z + Complex.I • signed w l).det := by
    simp only [det_signed hw]
    exact evC_sum univ (fun l : V ≃ Fin (Fintype.card V) => wt (fun i => π (six i)) (l (m 0)).val (l (m 1)).val (l (m 2)).val)
      (fun l => cf w fun v => (l v).val) univ z
  rw [h1]
  unfold markedAverage
  simp only [card_withOrder m, mul_div_assoc', ← sum_div]
  congr 1
  rw [← six_bij.sum_comp]
  simp only [wt_six, Complex.ofReal_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, ← univ_inter (withOrder m (six i)), ← sum_ite_mem]
  refine sum_congr rfl fun l _ => ?_
  simp only [mem_withOrder]
  split_ifs <;> simp

/-- **Theorem 2.** -/
theorem marked_stable {w : V → V → ℝ} (hw : ∀ u v, w u v = w v u) (m : Fin 3 ↪ V) {π : Equiv.Perm (Fin 3) → ℝ}
    (hπ : ∀ σ, 0 ≤ π σ) (hs : ∑ σ, π σ = 1) {z : V → ℂ} (hz : ∀ v, 0 < (z v).im) : markedAverage w m π z ≠ 0 := by
  rw [markedAverage_eq hw]
  refine div_ne_zero (E_stable rfl hw (fun i => hπ _) ?_ (m.injective.ne (by decide)) (m.injective.ne (by decide))
    (m.injective.ne (by decide)) univ z hz) (by exact_mod_cast (withOrder_pos m).ne')
  rw [← hs]; exact six_bij.sum_comp π

theorem marked_conj {w : V → V → ℝ} (hw : ∀ u v, w u v = w v u) (m : Fin 3 ↪ V) (π : Equiv.Perm (Fin 3) → ℝ) (z : V → ℂ) :
    markedAverage w m π (fun v => (starRingEnd ℂ) (z v)) = (starRingEnd ℂ) (markedAverage w m π z) := by
  rw [markedAverage_eq hw, markedAverage_eq hw]
  unfold evC ev
  simp [map_sum, map_mul]

theorem marked_real {w : V → V → ℝ} (hw : ∀ u v, w u v = w v u) (m : Fin 3 ↪ V) (π : Equiv.Perm (Fin 3) → ℝ) (x : V → ℝ) :
    (markedAverage w m π fun v => (x v : ℂ)).im = 0 := by
  have := marked_conj hw m π fun v => (x v : ℂ)
  simp only [Complex.conj_ofReal] at this
  exact Complex.conj_eq_iff_im.1 this.symm

theorem marked_shift {w : V → V → ℝ} (hw : ∀ u v, w u v = w v u) (m : Fin 3 ↪ V) {π : Equiv.Perm (Fin 3) → ℝ}
    (hπ : ∀ σ, 0 ≤ π σ) (hs : ∑ σ, π σ = 1) (d : V → ℝ) {x : ℂ} (hx : markedAverage w m π (fun v => x - d v) = 0) : x.im = 0 := by
  rcases lt_trichotomy x.im 0 with h | h | h
  · exfalso
    refine marked_stable hw m hπ hs (z := fun v => (starRingEnd ℂ) (x - d v)) (fun v => by simpa using h) ?_
    rw [marked_conj hw, hx, map_zero]
  · exact h
  · exact absurd hx (marked_stable hw m hπ hs fun v => by simpa using h)

end Schubr
