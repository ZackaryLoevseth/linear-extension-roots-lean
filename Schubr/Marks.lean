module

public import Schubr.Position
public import Schubr.Law
public import Schubr.Propagate

/-! # Three marks: the pair inequality -/

@[expose] public section

open Finset

namespace Schubr

variable {V : Type*} [DecidableEq V] [Fintype V] {w : V → V → ℝ} {N : ℕ}

/-- positions with `v` at `d` and the rest at `0` -/
def at1 (N : ℕ) [NeZero N] (v : V) (d : ℕ) : V → Fin N := fun y => if y = v then Fin.ofNat N d else 0

theorem shift_eq [NeZero N] {M S : Finset V} {p q : V → Fin N} (r : Fin N) (h : ∀ y ∈ M, y ∈ S → q y = p y + r) :
    m w M p S = m w M q S := by
  rw [← m_rot M p r S]; exact m_local fun y h1 h2 => (h y h1 h2).symm

theorem single [NeZero N] {M S : Finset V} {u : V} (hS : ∀ y ∈ M, y ∈ S → y = u) (p q : V → Fin N) :
    m w M p S = m w M q S :=
  shift_eq (q u - p u) fun y h1 h2 => by rw [hS y h1 h2]; abel

theorem neg_eq [NeZero N] (hw : ∀ u v, w u v = w v u) {M S : Finset V} {p q : V → Fin N} (r : Fin N)
    (h : ∀ y ∈ M, y ∈ S → q y = -p y + r) : m w M p S = m w M q S := by
  rw [← m_refl hw M p S]
  refine shift_eq (r - (0 : Fin N).rev) fun y h1 h2 => ?_
  rw [h y h1 h2]
  have : (p y).rev = -p y + (0 : Fin N).rev := by
    ext
    have := (p y).2
    rw [Fin.val_add, Fin.val_rev, Fin.val_rev, Fin.val_neg', Fin.val_zero]
    by_cases h0 : (p y).val = 0
    · rw [h0]; simp
    · rw [Nat.mod_eq_of_lt (show N - (p y).val < N by omega), Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; try omega
  rw [this]; abel

theorem pair_sym [NeZero N] (hw : ∀ u v, w u v = w v u) {M S : Finset V} {u v : V}
    (huv : u ≠ v) (hS : ∀ y ∈ M, y ∈ S → y = u ∨ y = v) {d : ℕ} (h1 : d ≤ N) :
    m w M (at1 N v (N - d)) S = m w M (at1 N v d) S := by
  refine (neg_eq hw 0 fun y hy hyS => ?_).symm
  unfold at1
  rcases hS y hy hyS with rfl | rfl
  · simp [huv]
  · simp only [ite_true, add_zero]
    rw [eq_neg_iff_add_eq_zero]
    ext
    rw [Fin.val_add, Fin.val_ofNat, Fin.val_ofNat, ← Nat.add_mod, Nat.sub_add_cancel h1, Nat.mod_self, Fin.val_zero]

theorem pair_dist [NeZero N] (hw : ∀ u v, w u v = w v u) {M S : Finset V} {u v : V}
    (huv : u ≠ v) (hS : ∀ y ∈ M, y ∈ S → y = u ∨ y = v) (p : V → Fin N) :
    m w M p S = m w M (at1 N v (dd (p u) (p v))) S := by
  have h1 := (p u).2; have h2 := (p v).2
  rcases le_total (p u).val (p v).val with h | h
  · refine shift_eq (-p u) fun y hy hyS => ?_
    unfold at1 dd
    rcases hS y hy hyS with rfl | rfl
    · simp [huv]
    · simp only [ite_true]
      rw [← sub_eq_add_neg, eq_sub_iff_add_eq]
      ext
      rw [Fin.val_add, Fin.val_ofNat, Nat.mod_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
  · refine neg_eq hw (p u) fun y hy hyS => ?_
    unfold at1 dd
    rcases hS y hy hyS with rfl | rfl
    · simp [huv]
    · simp only [ite_true]
      rw [add_comm (-p y), ← sub_eq_add_neg, eq_sub_iff_add_eq]
      ext
      rw [Fin.val_add, Fin.val_ofNat, Nat.mod_add_mod, Nat.mod_eq_of_lt (by omega)]; omega

/-- positions `i, j, k` of `a, b, c` -/
def pos (a b : V) (s : Fin N × Fin N × Fin N) : V → Fin N :=
  fun y => if y = a then s.1 else if y = b then s.2.1 else s.2.2

/-- the averaged minors with weights `ν` for the positions of the marks -/
noncomputable def C (w : V → V → ℝ) (M : Finset V) (a b : V) (ν : Fin N × Fin N × Fin N → ℝ) (S : Finset V) : ℝ :=
  ∑ s, ν s * m w M (pos a b s) S

/-- the third order quantity from one configuration -/
theorem cayley {L a b c ab ac bc abc : ℝ}
    (h : ∀ t : ℝ, 0 ≤ (t * b + bc) * (t * a + ac) - (t * L + c) * (t * ab + abc)) :
    |L ^ 2 * abc - L * a * bc - L * b * ac - L * c * ab + 2 * a * b * c|
      ≤ 2 * Real.sqrt ((b * a - L * ab) * (c * a - L * ac) * (c * b - L * bc)) := by
  have hd := discrim_le_zero (a := b * a - L * ab) (b := b * ac + bc * a - L * abc - c * ab)
    (c := bc * ac - c * abc) (fun t => (h t).trans_eq (by ring))
  unfold discrim at hd
  rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
    ← Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  refine Real.abs_le_sqrt ?_
  have e : (L ^ 2 * abc - L * a * bc - L * b * ac - L * c * ab + 2 * a * b * c) ^ 2
      - 4 * ((b * a - L * ab) * (c * a - L * ac) * (c * b - L * bc))
      = L ^ 2 * ((b * ac + bc * a - L * abc - c * ab) ^ 2 - 4 * (b * a - L * ab) * (bc * ac - c * abc)) := by ring
  have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg L) hd
  linarith

/-- the averaged quadratic -/
theorem quad_nonneg {L a b c Tab Tac Tbc Tabc : ℝ} (hL : L ≠ 0)
    (h1 : 0 ≤ b * a - L * Tab) (h2 : 0 ≤ c * a - L * Tac) (h3 : 0 ≤ c * b - L * Tbc)
    (hR : (L ^ 2 * Tabc - L * a * Tbc - L * b * Tac - L * c * Tab + 2 * a * b * c) ^ 2
      ≤ 4 * ((b * a - L * Tab) * (c * a - L * Tac) * (c * b - L * Tbc))) (t : ℝ) :
    0 ≤ (t * b + Tbc) * (t * a + Tac) - (t * L + c) * (t * Tab + Tabc) := by
  set P := b * a - L * Tab with hP
  set Q := c * a - L * Tac
  set O := c * b - L * Tbc
  set R := L ^ 2 * Tabc - L * a * Tbc - L * b * Tac - L * c * Tab + 2 * a * b * c with hR'
  set Y := L * t + c with hY
  have e : L ^ 2 * ((t * b + Tbc) * (t * a + Tac) - (t * L + c) * (t * Tab + Tabc)) = P * Y ^ 2 - R * Y + O * Q := by
    simp only [P, Q, O, R, Y]; ring
  have hL2 : 0 < L ^ 2 := by positivity
  suffices 0 ≤ P * Y ^ 2 - R * Y + O * Q by rw [← e] at this; exact nonneg_of_mul_nonneg_right this hL2
  rcases eq_or_lt_of_le h1 with h | h
  · rw [← h] at hR ⊢
    have : R = 0 := by nlinarith [sq_nonneg R]
    rw [this]; simp; exact mul_nonneg h3 h2
  · have : 0 ≤ 4 * P * (P * Y ^ 2 - R * Y + O * Q) := by nlinarith [sq_nonneg (2 * P * Y - R)]
    exact nonneg_of_mul_nonneg_right this (by positivity)

/-- weights normalised -/
noncomputable def nu (N : ℕ) (l : Fin 6 → ℝ) (s : Fin N × Fin N × Fin N) : ℝ := wt l s.1 s.2.1 s.2.2 / T3 N (wt l)

theorem T3_fin (φ : ℕ → ℕ → ℕ → ℝ) : T3 N φ = ∑ s : Fin N × Fin N × Fin N, φ s.1 s.2.1 s.2.2 := by
  unfold T3
  rw [Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range N, ∑ k ∈ range N, φ i j k)]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range (fun j => ∑ k ∈ range N, φ i j k)]
  exact sum_congr rfl fun j _ => (Fin.sum_univ_eq_sum_range (fun k => φ i j k) N).symm

theorem nu_nonneg {l : Fin 6 → ℝ} (hl : ∀ i, 0 ≤ l i) (s : Fin N × Fin N × Fin N) : 0 ≤ nu N l s :=
  div_nonneg (wt_nonneg hl _ _ _) (sum_nonneg fun i _ => sum_nonneg fun j _ => sum_nonneg fun k _ => wt_nonneg hl _ _ _)

theorem nu_sum {l : Fin 6 → ℝ} (hZ : 0 < T3 N (wt l)) : ∑ s, nu N l s = 1 := by
  unfold nu; rw [← sum_div, ← T3_fin, div_self hZ.ne']


/-- the averages over the positions of the marks, as real numbers -/
theorem averages {l : Fin 6 → ℝ} (hl : ∀ i, 0 ≤ l i) (hs : ∑ i, l i = 1) (hZ : 0 < T3 N (wt l)) {L A B D : ℝ} (hL : L ≠ 0)
    {f g h : ℕ → ℝ} (hf : ∀ d, 0 ≤ f d) (hg : ∀ d, 0 ≤ g d) (hh : ∀ d, 0 ≤ h d)
    (sf : ∀ d, 0 < d → d < N → f (N - d) = f d) (sg : ∀ d, 0 < d → d < N → g (N - d) = g d)
    (sh : ∀ d, 0 < d → d < N → h (N - d) = h d) {ab ac bc abc : Fin N × Fin N × Fin N → ℝ}
    (fe : ∀ s, f (dd s.1 s.2.1) = B * A - L * ab s) (ge : ∀ s, g (dd s.1 s.2.2) = D * A - L * ac s)
    (he : ∀ s, h (dd s.2.1 s.2.2) = D * B - L * bc s)
    (hq : ∀ s, ∀ t : ℝ, 0 ≤ (t * B + bc s) * (t * A + ac s) - (t * L + D) * (t * ab s + abc s)) (t : ℝ) :
    0 ≤ (t * B + ∑ s, nu N l s * bc s) * (t * A + ∑ s, nu N l s * ac s)
      - (t * L + D) * (t * ∑ s, nu N l s * ab s + ∑ s, nu N l s * abc s) := by
  have main := law_ineq N hl hs hf hg hh sf sg sh
  have n0 := nu_nonneg (N := N) hl
  have n1 := nu_sum hZ
  set Z := T3 N (wt l) with hZd
  have cE : ∀ (φ : ℕ → ℕ → ℕ → ℝ), T3 N (fun i j k => wt l i j k * φ i j k) = Z * ∑ s, nu N l s * φ s.1 s.2.1 s.2.2 := by
    intro φ
    rw [T3_fin, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    unfold nu; rw [← hZd]; field_simp
  rw [cE (fun i j k => f (dd i j)), cE (fun i j k => g (dd i k)), cE (fun i j k => h (dd j k)),
    cE (fun i j k => Real.sqrt (f (dd i j) * g (dd i k) * h (dd j k)))] at main
  let r : Fin N × Fin N × Fin N → ℝ := fun s => L ^ 2 * abc s - L * A * bc s - L * B * ac s - L * D * ab s + 2 * A * B * D
  have hr : ∀ s, |r s| ≤ 2 * Real.sqrt (f (dd s.1 s.2.1) * g (dd s.1 s.2.2) * h (dd s.2.1 s.2.2)) := by
    intro s; rw [fe, ge, he]; exact cayley (hq s)
  have lin : ∀ (K : ℝ) (φ : Fin N × Fin N × Fin N → ℝ), ∑ s, nu N l s * (K - L * φ s) = K - L * ∑ s, nu N l s * φ s := by
    intro K φ
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, n1, one_mul, mul_sum]
    congr 1; exact sum_congr rfl fun s _ => by ring
  have ef : ∑ s : Fin N × Fin N × Fin N, nu N l s * f (dd s.1 s.2.1) = B * A - L * ∑ s, nu N l s * ab s := by
    simp only [fe]; rw [lin]
  have eg : ∑ s : Fin N × Fin N × Fin N, nu N l s * g (dd s.1 s.2.2) = D * A - L * ∑ s, nu N l s * ac s := by
    simp only [ge]; rw [lin]
  have eh : ∑ s : Fin N × Fin N × Fin N, nu N l s * h (dd s.2.1 s.2.2) = D * B - L * ∑ s, nu N l s * bc s := by
    simp only [he]; rw [lin]
  have er : ∑ s, nu N l s * r s = L ^ 2 * (∑ s, nu N l s * abc s) - L * A * (∑ s, nu N l s * bc s)
      - L * B * (∑ s, nu N l s * ac s) - L * D * (∑ s, nu N l s * ab s) + 2 * A * B * D := by
    have : 2 * A * B * D = ∑ s, nu N l s * (2 * A * B * D) := by rw [← sum_mul, n1, one_mul]
    rw [this]
    simp only [mul_sum]
    rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun s _ => by simp only [r]; ring
  rw [ef, eg, eh] at main
  set X := ∑ s : Fin N × Fin N × Fin N, nu N l s * Real.sqrt (f (dd s.1 s.2.1) * g (dd s.1 s.2.2) * h (dd s.2.1 s.2.2)) with hX
  have hrX : |∑ s, nu N l s * r s| ≤ 2 * X := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [hX, mul_sum]
    refine sum_le_sum fun s _ => ?_
    rw [abs_mul, abs_of_nonneg (n0 s)]
    calc nu N l s * |r s| ≤ nu N l s * (2 * Real.sqrt (f (dd s.1 s.2.1) * g (dd s.1 s.2.2) * h (dd s.2.1 s.2.2))) :=
          mul_le_mul_of_nonneg_left (hr s) (n0 s)
      _ = _ := by ring
  have q1 := ef ▸ sum_nonneg fun s _ => mul_nonneg (n0 s) (hf _)
  have q2 := eg ▸ sum_nonneg fun s _ => mul_nonneg (n0 s) (hg _)
  have q3 := eh ▸ sum_nonneg fun s _ => mul_nonneg (n0 s) (hh _)
  rw [er] at hrX
  generalize (∑ s, nu N l s * ab s) = Tab at *
  generalize (∑ s, nu N l s * ac s) = Tac at *
  generalize (∑ s, nu N l s * bc s) = Tbc at *
  generalize (∑ s, nu N l s * abc s) = Tabc at *
  have hX2 : X ^ 2 ≤ (B * A - L * Tab) * (D * A - L * Tac) * (D * B - L * Tbc) := by
    have hZ3 : 0 < Z ^ 3 := by positivity
    refine le_of_mul_le_mul_left ?_ hZ3
    calc Z ^ 3 * X ^ 2 = Z * (Z * X) ^ 2 := by ring
      _ ≤ _ := main
      _ = _ := by ring
  refine quad_nonneg hL q1 q2 q3 ?_ t
  rw [← sq_abs]
  have := pow_le_pow_left₀ (abs_nonneg _) hrX 2
  rw [mul_pow] at this
  linarith

section pieces
variable [NeZero N] {a b c : V} {W M : Finset V}

theorem notW (ha : a ∉ W) (hb : b ∉ W) (hc : c ∉ W) (hM : M = {a, b, c}) {y : V} (hy : y ∈ M) {S : Finset V} (h : S ⊆ W) : y ∉ S := by
  subst hM
  simp only [mem_insert, mem_singleton] at hy
  rcases hy with rfl | rfl | rfl
  exacts [fun h' => ha (h h'), fun h' => hb (h h'), fun h' => hc (h h')]

theorem ev0 (hW : ∀ y ∈ M, ∀ S ⊆ W, y ∉ S) (q q' : V → Fin N) (z : V → ℝ) : ev (m w M q) W z = ev (m w M q') W z :=
  ev_congr (fun S h => m_local fun v h1 h2 => absurd h2 (hW v h1 S h)) fun _ _ => rfl

theorem ev1 (hW : ∀ y ∈ M, ∀ S ⊆ W, y ∉ S) (u : V) (q q' : V → Fin N) (z : V → ℝ) :
    ev (sh u (m w M q)) W z = ev (sh u (m w M q')) W z :=
  ev_congr (fun S h => single (u := u) (fun y h1 h2 => by
    rcases mem_insert.1 h2 with h2 | h2
    · exact h2
    · exact absurd h2 (hW y h1 S h)) _ _) fun _ _ => rfl

theorem two_marks (hW : ∀ y ∈ M, ∀ S ⊆ W, y ∉ S) (u v : V) (S : Finset V) (h : S ⊆ W) :
    ∀ y ∈ M, y ∈ insert v (insert u S) → y = u ∨ y = v := fun y h1 h2 => by
  rcases mem_insert.1 h2 with h2 | h2
  · exact Or.inr h2
  · rcases mem_insert.1 h2 with h2 | h2
    · exact Or.inl h2
    · exact absurd h2 (hW y h1 S h)

theorem ev2 (hw : ∀ u v, w u v = w v u) (hW : ∀ y ∈ M, ∀ S ⊆ W, y ∉ S) {u v : V} (huv : u ≠ v) (q : V → Fin N) (z : V → ℝ) :
    ev (sh u (sh v (m w M q))) W z = ev (sh u (sh v (m w M (at1 N v (dd (q u) (q v)))))) W z :=
  ev_congr (fun S h => pair_dist hw huv (two_marks hW u v S h) q) fun _ _ => rfl

theorem ev2_sym (hw : ∀ u v, w u v = w v u) (hW : ∀ y ∈ M, ∀ S ⊆ W, y ∉ S) {u v : V} (huv : u ≠ v) {d : ℕ} (hd : d ≤ N) (z : V → ℝ) :
    ev (sh u (sh v (m w M (at1 N v (N - d))))) W z = ev (sh u (sh v (m w M (at1 N v d)))) W z :=
  ev_congr (fun S h => pair_sym hw huv (two_marks hW u v S h) hd) fun _ _ => rfl

theorem pair_nonneg (hw : ∀ u v, w u v = w v u) (hW : ∀ y ∈ M, ∀ S ⊆ W, y ∉ S) {u v : V} (huv : u ≠ v) (hu : u ∉ W) (hv : v ∉ W)
    (q : V → Fin N) (z : V → ℝ) : 0 ≤ ev (sh v (m w M (0 : V → Fin N))) W z * ev (sh u (m w M (0 : V → Fin N))) W z
      - ev (m w M (0 : V → Fin N)) W z * ev (sh u (sh v (m w M q))) W z := by
  have := (m_stable' hw M q (insert u (insert v W))).rayleigh u (mem_insert_self _ _) v
    (mem_insert_of_mem (mem_insert_self _ _)) huv z
  rw [erase_insert (by simp [huv, hu]), erase_insert hv] at this
  unfold Dl at this
  rwa [ev1 hW v q 0, ev1 hW u q 0, ev0 hW q 0] at this

theorem triple_nonneg (hw : ∀ u v, w u v = w v u) (hW : ∀ y ∈ M, ∀ S ⊆ W, y ∉ S) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∉ W) (hb : b ∉ W) (hc : c ∉ W) (q : V → Fin N) (z : V → ℝ) (t : ℝ) :
    0 ≤ (t * ev (sh b (m w M (0 : V → Fin N))) W z + ev (sh b (sh c (m w M q))) W z)
        * (t * ev (sh a (m w M (0 : V → Fin N))) W z + ev (sh a (sh c (m w M q))) W z)
      - (t * ev (m w M (0 : V → Fin N)) W z + ev (sh c (m w M (0 : V → Fin N))) W z)
        * (t * ev (sh a (sh b (m w M q))) W z + ev (sh a (sh b (sh c (m w M q)))) W z) := by
  have := (m_stable' hw M q (insert a (insert b (insert c W)))).rayleigh a (mem_insert_self _ _) b
    (mem_insert_of_mem (mem_insert_self _ _)) hab (Function.update z c t)
  rw [erase_insert (by simp [hab, hac, ha]), erase_insert (by simp [hbc, hb]), Dl_insert _ hc] at this
  have hx : ∀ d : Finset V → ℝ, ev d W (Function.update z c t) = ev d W z := fun d =>
    ev_congr (fun _ _ => rfl) fun v hv => Function.update_of_ne (fun e => hc (by rw [← e]; exact hv)) _ _
  simp only [hx, Function.update_self] at this
  rw [ev1 hW b q 0, ev1 hW a q 0, ev0 hW q 0, ev1 hW c q 0, sh_comm _ c b, sh_comm _ c a, sh_comm _ c a, sh_comm _ c b] at this
  exact this

end pieces

/-- the pair inequality for the averaged minors, where the leading term is not zero -/
theorem marks_gen [NeZero N] (hw : ∀ u v, w u v = w v u) {l : Fin 6 → ℝ} (hl : ∀ i, 0 ≤ l i) (hs : ∑ i, l i = 1)
    (hZ : 0 < T3 N (wt l)) {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {W M : Finset V}
    (ha : a ∉ W) (hb : b ∉ W) (hc : c ∉ W) (hW : ∀ y ∈ M, ∀ S ⊆ W, y ∉ S) (z : V → ℝ)
    (hL : ev (m w M (0 : V → Fin N)) W z ≠ 0) : 0 ≤ Dl (C w M a b (nu N l)) (insert c W) a b z := by
  have pa : ∀ s : Fin N × Fin N × Fin N, pos a b s a = s.1 := fun s => by simp [pos]
  have pb : ∀ s : Fin N × Fin N × Fin N, pos a b s b = s.2.1 := fun s => by simp [pos, hab.symm]
  have pc : ∀ s : Fin N × Fin N × Fin N, pos a b s c = s.2.2 := fun s => by simp [pos, hac.symm, hbc.symm]
  have n1 := nu_sum hZ
  have key := averages hl hs hZ hL
    (f := fun d => ev (sh b (m w M (0 : V → Fin N))) W z * ev (sh a (m w M (0 : V → Fin N))) W z
        - ev (m w M (0 : V → Fin N)) W z * ev (sh a (sh b (m w M (at1 N b d)))) W z)
    (g := fun d => ev (sh c (m w M (0 : V → Fin N))) W z * ev (sh a (m w M (0 : V → Fin N))) W z
        - ev (m w M (0 : V → Fin N)) W z * ev (sh a (sh c (m w M (at1 N c d)))) W z)
    (h := fun d => ev (sh c (m w M (0 : V → Fin N))) W z * ev (sh b (m w M (0 : V → Fin N))) W z
        - ev (m w M (0 : V → Fin N)) W z * ev (sh b (sh c (m w M (at1 N c d)))) W z)
    (ab := fun s => ev (sh a (sh b (m w M (pos a b s)))) W z) (ac := fun s => ev (sh a (sh c (m w M (pos a b s)))) W z)
    (bc := fun s => ev (sh b (sh c (m w M (pos a b s)))) W z) (abc := fun s => ev (sh a (sh b (sh c (m w M (pos a b s))))) W z)
    (fun d => pair_nonneg hw hW hab ha hb _ z) (fun d => pair_nonneg hw hW hac ha hc _ z) (fun d => pair_nonneg hw hW hbc hb hc _ z)
    (fun d _ h2 => by simp only [ev2_sym hw hW hab h2.le]) (fun d _ h2 => by simp only [ev2_sym hw hW hac h2.le])
    (fun d _ h2 => by simp only [ev2_sym hw hW hbc h2.le])
    (fun s => by simp only [ev2 hw hW hab (pos a b s), pa, pb]) (fun s => by simp only [ev2 hw hW hac (pos a b s), pa, pc])
    (fun s => by simp only [ev2 hw hW hbc (pos a b s), pb, pc])
    (fun s t => triple_nonneg hw hW hab hac hbc ha hb hc (pos a b s) z t) (z c)
  have const : ∀ (K : ℝ) (φ : Fin N × Fin N × Fin N → ℝ), (∀ s, φ s = K) → ∑ s, nu N l s * φ s = K := fun K φ e => by
    rw [sum_congr rfl fun s _ => by rw [e s], ← sum_mul, n1, one_mul]
  have t0 : ev (C w M a b (nu N l)) W z = _ := (ev_sum _ _ (fun s => m w M (pos a b s)) _ _).trans (const _ _ fun s => ev0 hW _ 0 z)
  have ta : ev (sh a (C w M a b (nu N l))) W z = _ := (ev_sum _ _ (fun s => sh a (m w M (pos a b s))) _ _).trans (const _ _ fun s => ev1 hW a _ 0 z)
  have tb : ev (sh b (C w M a b (nu N l))) W z = _ := (ev_sum _ _ (fun s => sh b (m w M (pos a b s))) _ _).trans (const _ _ fun s => ev1 hW b _ 0 z)
  have tc : ev (sh c (C w M a b (nu N l))) W z = _ := (ev_sum _ _ (fun s => sh c (m w M (pos a b s))) _ _).trans (const _ _ fun s => ev1 hW c _ 0 z)
  have tab : ev (sh a (sh b (C w M a b (nu N l)))) W z = _ := ev_sum _ _ (fun s => sh a (sh b (m w M (pos a b s)))) _ _
  have tac : ev (sh a (sh c (C w M a b (nu N l)))) W z = _ := ev_sum _ _ (fun s => sh a (sh c (m w M (pos a b s)))) _ _
  have tbc : ev (sh b (sh c (C w M a b (nu N l)))) W z = _ := ev_sum _ _ (fun s => sh b (sh c (m w M (pos a b s)))) _ _
  have tabc : ev (sh a (sh b (sh c (C w M a b (nu N l))))) W z = _ := ev_sum _ _ (fun s => sh a (sh b (sh c (m w M (pos a b s))))) _ _
  rw [Dl_insert _ hc, sh_comm _ c b, sh_comm _ c a, sh_comm _ c a, sh_comm _ c b, t0, ta, tb, tc, tab, tac, tbc, tabc]
  exact key

/-- the pair inequality for the averaged minors -/
theorem marks_pair [NeZero N] (hw : ∀ u v, w u v = w v u) {l : Fin 6 → ℝ} (hl : ∀ i, 0 ≤ l i) (hs : ∑ i, l i = 1)
    (hZ : 0 < T3 N (wt l)) {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {W : Finset V}
    (ha : a ∉ W) (hb : b ∉ W) (hc : c ∉ W) (x : V → ℝ) :
    0 ≤ Dl (C w {a, b, c} a b (nu N l)) (insert c W) a b x := by
  have hW : ∀ y ∈ ({a, b, c} : Finset V), ∀ S ⊆ W, y ∉ S := fun y hy S h => notW ha hb hc rfl hy h
  have hq : evP (m w {a, b, c} (0 : V → Fin N)) W x ≠ 0 := by
    intro h
    have := (evP_deg W x (m w {a, b, c} (0 : V → Fin N))).2
    rw [h, m_empty] at this; simp at this
  have hF : Continuous fun e : ℝ => Dl (C w {a, b, c} a b (nu N l)) (insert c W) a b (fun v => x v + e) :=
    (continuous_Dl _ _ _ _).comp (by fun_prop)
  have := nonneg_generic hq hF fun e _ hne =>
    marks_gen hw hl hs hZ hab hac hbc ha hb hc hW _ (by rwa [evP_eval] at hne)
  simpa using this

end Schubr
