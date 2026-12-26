module

public import Schubr.Stab
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # From the grid to labellings -/

@[expose] public section

open Finset Filter Topology

namespace Schubr

variable {V : Type*} [DecidableEq V] [Fintype V] {w : V → V → ℝ} {N n : ℕ}

/-- the term of a configuration `x` -/
noncomputable def term (w : V → V → ℝ) (l : Fin 6 → ℝ) (a b c : V) (x : V → ℕ) (S : Finset V) : ℝ :=
  wt l (x a) (x b) (x c) * cf w x S

theorem term_mono (l : Fin 6 → ℝ) (a b c : V) (x y : V → ℕ) (h : ∀ u v, x u < x v ↔ y u < y v) (S : Finset V) :
    term w l a b c x S = term w l a b c y S := by
  unfold term
  congr 1
  · unfold wt; simp only [h]
  · refine cf_sign y x (fun _ => 1) (fun _ => by norm_num) (fun u v => ?_) S
    unfold sgn; simp only [h]; ring

/-- the sum over the grid -/
noncomputable def F (N : ℕ) (w : V → V → ℝ) (l : Fin 6 → ℝ) (a b c : V) (S : Finset V) : ℝ :=
  ∑ x : V → Fin N, term w l a b c (fun v => (x v).val) S

theorem F_eq [NeZero N] {l : Fin 6 → ℝ} (hZ : 0 < T3 N (wt l)) {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (S : Finset V) :
    (N : ℝ) ^ 3 * F N w l a b c S = (N : ℝ) ^ Fintype.card V * T3 N (wt l) * C w {a, b, c} a b (nu N l) S := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  let H : (V → Fin N) → ℝ := fun x => term w l a b c (fun v => (x v).val) S
  have e1 : (N : ℝ) ^ 3 * F N w l a b c S = ∑ x : V → Fin N, ∑ i, ∑ j, ∑ k,
      H (Function.update (Function.update (Function.update x a i) b j) c k) := by
    have r1 := resample a fun x => ∑ j, ∑ k, H (Function.update (Function.update x b j) c k)
    have r2 := resample b fun x => ∑ k, H (Function.update x c k)
    have r3 := resample c H
    rw [r1, r2, r3]; unfold F; ring
  rw [e1, sum_comm]
  have e2 : ∀ i j k : Fin N, ∀ x : V → Fin N, H (Function.update (Function.update (Function.update x a i) b j) c k)
      = wt l i j k * cf w (fun v => (ov {a, b, c} (pos a b (i, j, k)) x v).val) S := by
    intro i j k x
    have : Function.update (Function.update (Function.update x a i) b j) c k = ov {a, b, c} (pos a b (i, j, k)) x := by
      funext v; unfold ov pos
      by_cases h1 : v = a
      · subst h1; simp [hab, hac]
      · by_cases h2 : v = b
        · subst h2; simp [hbc, h1]
        · by_cases h3 : v = c
          · subst h3; simp [h1, h2]
          · simp [h1, h2, h3]
    simp only [H, term]
    rw [this]
    congr 1
    simp [ov, pos, hab.symm, hac.symm, hbc.symm]
  have e3 : (N : ℝ) ^ Fintype.card V * T3 N (wt l) * C w {a, b, c} a b (nu N l) S
      = ∑ s : Fin N × Fin N × Fin N, wt l s.1 s.2.1 s.2.2 * ∑ x : V → Fin N, cf w (fun v => (ov {a, b, c} (pos a b s) x v).val) S := by
    unfold C m nu
    rw [mul_sum]
    refine sum_congr rfl fun s _ => ?_
    have := hZ.ne'
    field_simp
  rw [e3, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun x _ => e2 i j k x

/-- the sum over labellings -/
noncomputable def E (n : ℕ) (w : V → V → ℝ) (l : Fin 6 → ℝ) (a b c : V) (S : Finset V) : ℝ :=
  ∑ e : V ≃ Fin n, term w l a b c (fun v => (e v).val) S

theorem comp_bij (hn : Fintype.card V = n) : Function.Bijective
    fun p : (Fin n ↪o Fin N) × (V ≃ Fin n) => p.2.toEmbedding.trans p.1.toEmbedding := by
  constructor
  · rintro ⟨i, e⟩ ⟨i', e'⟩ h
    have h1 : ∀ v, i (e v) = i' (e' v) := fun v => DFunLike.congr_fun h v
    have h2 : i = i' := by
      refine DFunLike.coe_injective ((i.strictMono.range_inj_of_wellFoundedLT i'.strictMono).1 ?_)
      ext y; constructor
      · rintro ⟨t, rfl⟩; exact ⟨e' (e.symm t), by rw [← h1]; simp⟩
      · rintro ⟨t, rfl⟩; exact ⟨e (e'.symm t), by rw [h1]; simp⟩
    subst h2
    have : e = e' := Equiv.ext fun v => i.injective (h1 v)
    rw [this]
  · intro φ
    have hs : (univ.image φ).card = n := by rw [card_image_of_injective _ φ.injective, card_univ, hn]
    have h1 : ∀ v, ∃ t, (univ.image φ).orderEmbOfFin hs t = φ v := fun v => by
      have : φ v ∈ Set.range ((univ.image φ).orderEmbOfFin hs) := by
        rw [range_orderEmbOfFin]; simp
      exact this
    choose e he using h1
    have hb : Function.Bijective e := by
      rw [Fintype.bijective_iff_injective_and_card]
      exact ⟨fun u v h => φ.injective (by rw [← he, ← he, h]), by simp [hn]⟩
    exact ⟨((univ.image φ).orderEmbOfFin hs, Equiv.ofBijective e hb), by ext v; simp [he]⟩

theorem sum_inj (hn : Fintype.card V = n) (l : Fin 6 → ℝ) (a b c : V) (S : Finset V) :
    ∑ x ∈ univ.filter (fun x : V → Fin N => Function.Injective x), term w l a b c (fun v => (x v).val) S
      = Fintype.card (Fin n ↪o Fin N) * E n w l a b c S := by
  rw [sum_subtype (p := fun x : V → Fin N => Function.Injective x) _ (fun x => by simp),
    ← (Equiv.subtypeInjectiveEquivEmbedding V (Fin N)).symm.sum_comp,
    ← (Equiv.ofBijective _ (comp_bij (N := N) hn)).sum_comp, Fintype.sum_prod_type]
  have : ∀ i : Fin n ↪o Fin N, ∑ e : V ≃ Fin n, term w l a b c (fun v => (i (e v)).val) S = E n w l a b c S := fun i =>
    sum_congr rfl fun e _ => term_mono l a b c _ _ (fun u v => by rw [← Fin.lt_def, i.lt_iff_lt, Fin.lt_def]) S
  calc _ = ∑ i : Fin n ↪o Fin N, ∑ e : V ≃ Fin n, term w l a b c (fun v => (i (e v)).val) S := rfl
    _ = _ := by rw [sum_congr rfl fun i _ => this i]; simp

theorem card_count (hn : Fintype.card V = n) : Fintype.card (Fin n ↪o Fin N) * n.factorial = N.descFactorial n := by
  have h1 := Fintype.card_congr (Equiv.ofBijective _ (comp_bij (V := V) (N := N) hn))
  rw [Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_fin, hn, Fintype.card_equiv (Fintype.equivFinOfCardEq hn), hn] at h1
  exact h1

/-- a bound for all terms -/
theorem term_bound (w : V → V → ℝ) (l : Fin 6 → ℝ) (a b c : V) (S : Finset V) : ∃ B, 0 ≤ B ∧ ∀ x : V → ℕ, |term w l a b c x S| ≤ B := by
  let ty : (V → ℕ) → (V → V → Bool) := fun x u v => decide (x u < x v)
  have h : ∀ x y, ty x = ty y → term w l a b c x S = term w l a b c y S := fun x y e => term_mono l a b c x y (fun u v => by
    have := congrFun (congrFun e u) v; simpa [ty] using this) S
  have h2 : ∀ t : V → V → Bool, ∃ B, ∀ x, ty x = t → |term w l a b c x S| ≤ B := by
    intro t
    by_cases ht : ∃ y, ty y = t
    · obtain ⟨y, hy⟩ := ht
      exact ⟨|term w l a b c y S|, fun x hx => by rw [h x y (hx.trans hy.symm)]⟩
    · exact ⟨0, fun x hx => absurd ⟨x, hx⟩ ht⟩
  choose B hB using h2
  refine ⟨∑ t, |B t|, sum_nonneg fun _ _ => abs_nonneg _, fun x => ?_⟩
  exact ((hB _ x rfl).trans (le_abs_self _)).trans (single_le_sum (f := fun t => |B t|) (fun _ _ => abs_nonneg _) (mem_univ (ty x)))

theorem desc_lim (n : ℕ) : Tendsto (fun N : ℕ => (N : ℝ) ^ n / (N.descFactorial n : ℝ)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun N : ℕ => (1 - (n : ℝ) / N) ^ n) atTop (𝓝 1) := by
    have : Tendsto (fun N : ℕ => (n : ℝ) / N) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
    simpa using (tendsto_const_nhds (x := (1 : ℝ)).sub this).pow n
  have h2 := h1.inv₀ one_ne_zero
  rw [inv_one] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_
  · filter_upwards [eventually_ge_atTop (n + 1)] with N hN
    have hp : 0 < N.descFactorial n := Nat.descFactorial_pos.2 (by omega)
    rw [le_div_iff₀ (by exact_mod_cast hp), one_mul]
    exact_mod_cast Nat.descFactorial_le_pow N n
  · filter_upwards [eventually_ge_atTop (n + 1)] with N hN
    have hN0 : (0 : ℝ) < N := by have : 0 < N := by omega
                                 exact_mod_cast this
    have hnN : (n : ℝ) < N := by exact_mod_cast hN
    have hp : 0 < N.descFactorial n := Nat.descFactorial_pos.2 (by omega)
    have hd : 0 < 1 - (n : ℝ) / N := by rw [sub_pos, div_lt_one hN0]; exact hnN
    rw [div_le_iff₀ (by exact_mod_cast hp), ← div_eq_inv_mul, le_div_iff₀ (by positivity), ← mul_pow]
    have : (N : ℝ) * (1 - n / N) = ((N - n : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; field_simp
    rw [this]
    calc ((N - n : ℕ) : ℝ) ^ n ≤ ((N + 1 - n : ℕ) : ℝ) ^ n := by
          refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ n
          exact_mod_cast (show N - n ≤ N + 1 - n by omega)
      _ ≤ _ := by exact_mod_cast Nat.pow_sub_le_descFactorial N n

theorem F_lim (hn : Fintype.card V = n) (l : Fin 6 → ℝ) (a b c : V) (S : Finset V) :
    Tendsto (fun N : ℕ => F N w l a b c S / Fintype.card (Fin n ↪o Fin N)) atTop (𝓝 (E n w l a b c S)) := by
  obtain ⟨B, B0, hB⟩ := term_bound w l a b c S
  rw [tendsto_iff_dist_tendsto_zero]
  have h0 : Tendsto (fun N : ℕ => B * n.factorial * ((N : ℝ) ^ n / (N.descFactorial n : ℝ) - 1)) atTop (𝓝 0) := by
    simpa using ((desc_lim n).sub_const 1).const_mul (B * n.factorial)
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h0
  filter_upwards [eventually_ge_atTop (n + 1)] with N hN
  have hp : 0 < N.descFactorial n := Nat.descFactorial_pos.2 (by omega)
  have hK := card_count (V := V) (N := N) hn
  set K := Fintype.card (Fin n ↪o Fin N)
  have hK0 : 0 < K := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hK; omega
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK0
  have hKr : (K : ℝ) * n.factorial = N.descFactorial n := by exact_mod_cast hK
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have split : F N w l a b c S = K * E n w l a b c S
      + ∑ x ∈ univ.filter (fun x : V → Fin N => ¬Function.Injective x), term w l a b c (fun v => (x v).val) S := by
    rw [← sum_inj hn, sum_filter_add_sum_filter_not]; rfl
  have cnt : ((univ.filter (fun x : V → Fin N => ¬Function.Injective x)).card : ℝ) = (N : ℝ) ^ n - N.descFactorial n := by
    have h1 := card_filter_add_card_filter_not (s := (univ : Finset (V → Fin N))) (fun x => Function.Injective x)
    have h2 : (univ.filter (fun x : V → Fin N => Function.Injective x)).card = N.descFactorial n := by
      rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding V (Fin N)), Fintype.card_embedding_eq,
        Fintype.card_fin, hn]
    rw [h2, card_univ, Fintype.card_fun, Fintype.card_fin, hn] at h1
    rw [eq_sub_iff_add_eq, add_comm]; exact_mod_cast h1
  rw [Real.dist_eq, split, add_div, mul_div_cancel_left₀ _ hK'.ne', add_sub_cancel_left, abs_div, abs_of_pos hK', div_le_iff₀ hK']
  calc |∑ x ∈ univ.filter (fun x : V → Fin N => ¬Function.Injective x), term w l a b c (fun v => (x v).val) S|
      ≤ ∑ x ∈ univ.filter (fun x : V → Fin N => ¬Function.Injective x), |term w l a b c (fun v => (x v).val) S| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ univ.filter (fun x : V → Fin N => ¬Function.Injective x), B := sum_le_sum fun _ _ => hB _
    _ = B * ((N : ℝ) ^ n - N.descFactorial n) := by rw [sum_const, nsmul_eq_mul, cnt, mul_comm]
    _ = _ := by rw [← hKr]; field_simp

theorem Dl_smul (r : ℝ) (c : Finset V → ℝ) (W : Finset V) (i j : V) (x : V → ℝ) :
    Dl (fun S => r * c S) W i j x = r ^ 2 * Dl c W i j x := by
  have h : ∀ d : Finset V → ℝ, ev (fun S => r * d S) W x = r * ev d W x := fun d => by
    unfold ev; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  have h2 : ∀ (k : V) (d : Finset V → ℝ), sh k (fun S => r * d S) = fun S => r * sh k d S := fun k d => rfl
  unfold Dl
  rw [h2, h2, h2, h, h, h, h]; ring

theorem E_rayleigh (hn : Fintype.card V = n) (hw : ∀ u v, w u v = w v u) {l : Fin 6 → ℝ} (hl : ∀ i, 0 ≤ l i) (hs : ∑ i, l i = 1)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (U : Finset V) : Rayleigh (E n w l a b c) U := by
  intro i hi j hj hij x
  have lim : Tendsto (fun N : ℕ => Dl (fun S => F N w l a b c S / Fintype.card (Fin n ↪o Fin N)) ((U.erase i).erase j) i j x) atTop
      (𝓝 (Dl (E n w l a b c) ((U.erase i).erase j) i j x)) := by
    have h : ∀ (A : Finset V → Finset V), Tendsto (fun N : ℕ => ev (fun S => F N w l a b c (A S) / Fintype.card (Fin n ↪o Fin N))
        ((U.erase i).erase j) x) atTop (𝓝 (ev (fun S => E n w l a b c (A S)) ((U.erase i).erase j) x)) := fun A => by
      unfold ev
      exact tendsto_finsetSum _ fun S _ => (F_lim hn l a b c (A S)).mul_const _
    unfold Dl
    exact ((h (insert j)).mul (h (insert i))).sub ((h id).mul (h fun S => insert j (insert i S)))
  refine ge_of_tendsto lim ?_
  filter_upwards [eventually_ge_atTop 3] with N hN
  have : NeZero N := ⟨by omega⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hZ : 0 < T3 N (wt l) := by
    have h1 := sum_wt N l (fun _ _ _ => 1)
    simp only [mul_one] at h1
    have h2 : 0 < tri N (fun _ _ _ => 1) := by
      rw [tri_eq_sigma]
      refine sum_pos (fun _ _ => one_pos) ⟨⟨1, (0, 2)⟩, ?_⟩
      simp only [mem_sigma, mem_range, mem_product, mem_Ico]; omega
    rw [show T3 N (wt l) = T3 N (fun i j k => wt l i j k) from rfl, h1]
    have h3 : l 0 + l 1 + l 2 + l 3 + l 4 + l 5 = 1 := by rw [← hs]; simp [Fin.sum_univ_succ]; ring
    calc (0 : ℝ) < tri N (fun _ _ _ => 1) := h2
      _ = _ := by linear_combination (-tri N (fun _ _ _ => 1)) * h3
  have e : (fun S => F N w l a b c S / Fintype.card (Fin n ↪o Fin N))
      = fun S => ((N : ℝ) ^ Fintype.card V * T3 N (wt l) / (N : ℝ) ^ 3 / Fintype.card (Fin n ↪o Fin N)) * C w {a, b, c} a b (nu N l) S := by
    funext S
    have := F_eq (w := w) hZ hab hac hbc S
    have h4 : F N w l a b c S = (N : ℝ) ^ Fintype.card V * T3 N (wt l) * C w {a, b, c} a b (nu N l) S / (N : ℝ) ^ 3 := by
      rw [← this]; field_simp
    rw [h4]; ring
  rw [e, Dl_smul]
  exact mul_nonneg (sq_nonneg _) (C_rayleigh hw hl hs hZ hab hac hbc U i hi j hj hij x)

/-- the constant term is not zero: some labelling has positive weight -/
theorem E_empty_ne (hn : Fintype.card V = n) {l : Fin 6 → ℝ} (hl : ∀ i, 0 ≤ l i) (hs : ∑ i, l i = 1)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : E n w l a b c ∅ ≠ 0 := by
  intro h
  have h1 : ∀ e : V ≃ Fin n, wt l (e a).val (e b).val (e c).val = 0 := by
    unfold E term at h
    simp only [cf_empty, mul_one] at h
    exact fun e => (sum_eq_zero_iff_of_nonneg fun e _ => wt_nonneg hl _ _ _).1 h e (mem_univ e)
  let e := Fintype.equivFinOfCardEq hn
  have g1 := h1 e
  have g2 := h1 ((Equiv.swap b c).trans e)
  have g3 := h1 ((Equiv.swap a b).trans e)
  have g4 := h1 ((Equiv.swap a c).trans e)
  have g5 := h1 (((Equiv.swap a b).trans (Equiv.swap b c)).trans e)
  have g6 := h1 (((Equiv.swap b c).trans (Equiv.swap a b)).trans e)
  simp only [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hab hac,
    Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm, Equiv.swap_apply_of_ne_of_ne hab.symm hbc] at g2 g3 g4 g5 g6
  have d1 : (e a).val ≠ (e b).val := fun h => hab (e.injective (Fin.ext h))
  have d2 : (e a).val ≠ (e c).val := fun h => hac (e.injective (Fin.ext h))
  have d3 : (e b).val ≠ (e c).val := fun h => hbc (e.injective (Fin.ext h))
  have hs' : l 0 + l 1 + l 2 + l 3 + l 4 + l 5 = 1 := by rw [← hs]; simp [Fin.sum_univ_succ]; ring
  have key : ∀ i j k : ℕ, i ≠ j → i ≠ k → j ≠ k →
      wt l i j k + wt l i k j + wt l j i k + wt l k j i + wt l k i j + wt l j k i = l 0 + l 1 + l 2 + l 3 + l 4 + l 5 := by
    intro i j k h1 h2 h3
    unfold wt
    rcases lt_or_gt_of_ne h1 with a1 | a1 <;> rcases lt_or_gt_of_ne h2 with a2 | a2 <;> rcases lt_or_gt_of_ne h3 with a3 | a3 <;>
      first
      | omega
      | (simp only [a1, a2, a3, a1.not_gt, a2.not_gt, a3.not_gt, and_true, and_false, ite_true, ite_false]; ring)
  have := key _ _ _ d1 d2 d3
  rw [g1, g2, g3, g4, g5, g6, hs'] at this
  norm_num at this

/-- **Three marks.** For any law `l` on the six orders of the marks `a, b, c` and all real symmetric weights `w`, the sum over
all labellings, each with the weight of the order of its marks, is stable. For `U = univ` this is `n!/6` times the polynomial
`F` of the paper: `evC_cf` says that its terms are the determinants of `diag z + iW`. -/
theorem E_stable (hn : Fintype.card V = n) (hw : ∀ u v, w u v = w v u) {l : Fin 6 → ℝ} (hl : ∀ i, 0 ≤ l i) (hs : ∑ i, l i = 1)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (U : Finset V) : Stable (E n w l a b c) U :=
  (stable_or_zero U _ (E_rayleigh hn hw hl hs hab hac hbc U)).resolve_right fun h =>
    E_empty_ne hn hl hs hab hac hbc (h ∅ (empty_subset _))

end Schubr
