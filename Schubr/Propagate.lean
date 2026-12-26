module

public import Schubr.Multiaffine
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Order.Interval.Set.Infinite

/-! # From one pair of variables to all pairs, through Cayley's hyperdeterminant -/

@[expose] public section

open Finset Filter Topology Polynomial

namespace Schubr

variable {V : Type*} [DecidableEq V]

/-- moving all variables by `X` -/
noncomputable def evP (c : Finset V → ℝ) (W : Finset V) (x : V → ℝ) : ℝ[X] := ev (fun S => C (c S)) W (fun v => C (x v) + X)

theorem evP_eval (c : Finset V → ℝ) (W : Finset V) (x : V → ℝ) (e : ℝ) :
    (evP c W x).eval e = ev c W (fun v => x v + e) := by
  unfold evP
  have := ev_map (evalRingHom e) (fun S => C (c S)) W (fun v => C (x v) + X)
  simpa using this

theorem evP_insert (c : Finset V → ℝ) {k : V} {W : Finset V} (hk : k ∉ W) (x : V → ℝ) :
    evP c (insert k W) x = (C (x k) + X) * evP c W x + evP (sh k c) W x := ev_insert _ hk _

theorem evP_deg (W : Finset V) (x : V → ℝ) : ∀ c : Finset V → ℝ, (evP c W x).natDegree ≤ W.card ∧
    (evP c W x).coeff W.card = c ∅ := by
  induction W using Finset.induction_on with
  | empty => intro c; unfold evP; rw [ev_empty]; simp
  | insert k W hk ih =>
    intro c
    rw [evP_insert c hk, card_insert_of_notMem hk]
    obtain ⟨h1, h2⟩ := ih c
    obtain ⟨h3, _⟩ := ih (sh k c)
    have hl : (C (x k) + X : ℝ[X]).natDegree ≤ 1 := by
      rw [add_comm]; exact (natDegree_X_add_C _).le
    constructor
    · refine (natDegree_add_le _ _).trans (max_le ?_ (h3.trans (Nat.le_succ _)))
      refine natDegree_mul_le.trans ?_; omega
    · rw [coeff_add, coeff_eq_zero_of_natDegree_lt (p := evP (sh k c) W x) (by omega), add_zero, add_comm W.card 1,
        coeff_mul_add_eq_of_natDegree_le hl h1, h2]
      simp

theorem small_ne {p : ℝ[X]} (hp : p ≠ 0) {δ : ℝ} (hδ : 0 < δ) : ∃ e, 0 < e ∧ e < δ ∧ p.eval e ≠ 0 := by
  by_contra h
  push Not at h
  exact hp (eq_zero_of_infinite_isRoot p ((Set.Ioo_infinite hδ).mono fun e (he : e ∈ Set.Ioo 0 δ) => h e he.1 he.2))

theorem nonneg_generic {p : ℝ[X]} (hp : p ≠ 0) {F : ℝ → ℝ} (hF : Continuous F)
    (h : ∀ e, 0 < e → p.eval e ≠ 0 → 0 ≤ F e) : 0 ≤ F 0 := by
  by_contra hn
  push Not at hn
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 (hF.continuousAt.eventually (gt_mem_nhds hn))
  obtain ⟨e, he, he2, he3⟩ := small_ne hp hδ
  have := hb (y := e) (by rw [Real.dist_eq, sub_zero, abs_of_pos he]; exact he2)
  exact absurd (h e he he3) (not_le.2 this)

/-- the algebra of the propagation step -/
theorem hyper {a0 ai aj ak aij aik ajk aijk : ℝ}
    (h : ∀ t : ℝ, 0 ≤ (t * aj + ajk) * (t * ai + aik) - (t * a0 + ak) * (t * aij + aijk))
    (hl : 0 < ak * ai - a0 * aik) (s : ℝ) :
    0 ≤ (s * ak + ajk) * (s * ai + aij) - (s * a0 + aj) * (s * aik + aijk) := by
  have h1 := discrim_le_zero (a := aj * ai - a0 * aij) (b := aj * aik + ajk * ai - a0 * aijk - ak * aij)
    (c := ajk * aik - ak * aijk) (fun t => (h t).trans_eq (by ring))
  unfold discrim at h1
  set l := ak * ai - a0 * aik with hl'
  have h2 : 4 * l * ((s * ak + ajk) * (s * ai + aij) - (s * a0 + aj) * (s * aik + aijk))
      = (2 * l * s + (ak * aij + ajk * ai - a0 * aijk - aj * aik)) ^ 2
        - ((aj * aik + ajk * ai - a0 * aijk - ak * aij) ^ 2 - 4 * (aj * ai - a0 * aij) * (ajk * aik - ak * aijk)) := by
    rw [hl']; ring
  have h3 : 0 ≤ 4 * l * ((s * ak + ajk) * (s * ai + aij) - (s * a0 + aj) * (s * aik + aijk)) := by
    rw [h2]; linarith [sq_nonneg (2 * l * s + (ak * aij + ajk * ai - a0 * aijk - aj * aik))]
  exact nonneg_of_mul_nonneg_right h3 (by linarith)

theorem Dl_insert (c : Finset V → ℝ) {W : Finset V} {k : V} (hk : k ∉ W) (i j : V) (x : V → ℝ) :
    Dl c (insert k W) i j x = (x k * ev (sh j c) W x + ev (sh k (sh j c)) W x) * (x k * ev (sh i c) W x + ev (sh k (sh i c)) W x)
      - (x k * ev c W x + ev (sh k c) W x) * (x k * ev (sh i (sh j c)) W x + ev (sh k (sh i (sh j c))) W x) := by
  unfold Dl; rw [ev_insert _ hk, ev_insert _ hk, ev_insert _ hk, ev_insert _ hk]

/-- one step: from the pair `i, j` to the pair `i, k` -/
theorem step {c : Finset V → ℝ} {U : Finset V} (c0 : c ∅ = 1) (c1 : ∀ v, c {v} = 0)
    (c2 : ∀ u v, u ≠ v → c {u, v} ≠ 0) {i j k : V} (hi : i ∈ U) (hj : j ∈ U) (hk : k ∈ U)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hst : Stable c (U.erase j))
    (h : ∀ x, 0 ≤ Dl c ((U.erase i).erase j) i j x) (x : V → ℝ) : 0 ≤ Dl c ((U.erase i).erase k) i k x := by
  obtain ⟨W, hW⟩ : ∃ W, W = ((U.erase i).erase j).erase k := ⟨_, rfl⟩
  have hkW : k ∉ W := hW ▸ notMem_erase _ _
  have hjW : j ∉ W := by rw [hW]; simp
  have e1 : (U.erase i).erase j = insert k W := by
    rw [hW, insert_erase]; simp [hjk.symm, hik.symm, hk]
  have e2 : (U.erase i).erase k = insert j W := by
    rw [hW, erase_right_comm (a := j), insert_erase]; simp [hjk, hij.symm, hj]
  have e3 : ((U.erase j).erase i).erase k = W := by rw [hW, erase_right_comm (a := j)]
  rw [e1] at h
  rw [e2]
  have hl : ∀ y, 0 ≤ Dl c W i k y := fun y => by
    have := hst.rayleigh i (mem_erase.2 ⟨hij, hi⟩) k (mem_erase.2 ⟨hjk.symm, hk⟩) hik y
    rwa [e3] at this
  let p : ℝ[X] := evP (sh k c) W x * evP (sh i c) W x - evP c W x * evP (sh i (sh k c)) W x
  have pe : ∀ e, p.eval e = Dl c W i k (fun v => x v + e) := fun e => by
    simp only [p, eval_sub, eval_mul, evP_eval]; rfl
  have hp : p ≠ 0 := by
    intro hp
    have h1 := congrArg (fun q : ℝ[X] => q.coeff (W.card + W.card)) hp
    obtain ⟨d1, d1'⟩ := evP_deg W x (sh k c)
    obtain ⟨d2, d2'⟩ := evP_deg W x (sh i c)
    obtain ⟨d3, d3'⟩ := evP_deg W x c
    obtain ⟨d4, d4'⟩ := evP_deg W x (sh i (sh k c))
    simp only [p, coeff_sub, coeff_zero] at h1
    rw [coeff_mul_add_eq_of_natDegree_le d1 d2, coeff_mul_add_eq_of_natDegree_le d3 d4, d1', d2', d3', d4'] at h1
    have s1 : sh k c ∅ = 0 := c1 k
    have s2 : sh i (sh k c) ∅ = c {k, i} := rfl
    rw [s1, s2, c0] at h1
    exact c2 k i hik.symm (by linarith)
  have hF : Continuous fun e : ℝ => Dl c (insert j W) i k (fun v => x v + e) :=
    (continuous_Dl _ _ _ _).comp (by fun_prop)
  have := nonneg_generic hp hF fun e _ hne => by
    rw [pe] at hne
    have hpos := lt_of_le_of_ne (hl _) (Ne.symm hne)
    rw [Dl_insert c hjW]
    have ht : ∀ t : ℝ, 0 ≤ Dl c (insert k W) i j (Function.update (fun v => x v + e) k t) := fun t => h _
    have hx : ∀ (t : ℝ) (d : Finset V → ℝ), ev d W (Function.update (fun v => x v + e) k t) = ev d W (fun v => x v + e) :=
      fun t d => ev_congr (fun _ _ => rfl) fun v hv => Function.update_of_ne (fun e' => hkW (by rw [← e']; exact hv)) _ _
    simp only [Dl_insert c hkW, hx, Function.update_self] at ht
    unfold Dl at hpos
    have r1 : sh k (sh i c) = sh i (sh k c) := by rw [sh_comm]
    have r2 : sh k (sh i (sh j c)) = sh i (sh j (sh k c)) := by rw [sh_comm _ k i, sh_comm _ k j]
    have r3 : sh j (sh i (sh k c)) = sh i (sh j (sh k c)) := by rw [sh_comm]
    have r4 : sh k (sh j c) = sh j (sh k c) := by rw [sh_comm]
    have r5 : sh j (sh i c) = sh i (sh j c) := by rw [sh_comm]
    rw [r1, r2, r4] at ht
    rw [r3, r5]
    exact hyper ht hpos _
  simpa using this

/-- **Propagation.** -/
theorem propagate {c : Finset V → ℝ} {U : Finset V} (c0 : c ∅ = 1) (c1 : ∀ v, c {v} = 0)
    (c2 : ∀ u v, u ≠ v → c {u, v} ≠ 0) (hst : ∀ k ∈ U, Stable c (U.erase k)) {a b : V} (ha : a ∈ U) (hb : b ∈ U)
    (hab : a ≠ b) (h : ∀ x, 0 ≤ Dl c ((U.erase a).erase b) a b x) : Rayleigh c U := by
  have symm : ∀ i j : V, (∀ x, 0 ≤ Dl c ((U.erase i).erase j) i j x) → ∀ x, 0 ≤ Dl c ((U.erase j).erase i) j i x :=
    fun i j h x => by rw [erase_right_comm, Dl_symm]; exact h x
  have Ha : ∀ j ∈ U, a ≠ j → ∀ x, 0 ≤ Dl c ((U.erase a).erase j) a j x := by
    intro j hj haj
    by_cases hjb : j = b
    · subst hjb; exact h
    · exact step c0 c1 c2 ha hb hj hab haj (Ne.symm hjb) (hst b hb) h
  intro i hi j hj hij
  by_cases hia : i = a
  · subst hia; exact Ha j hj hij
  by_cases hja : j = a
  · subst hja; exact symm _ _ (Ha i hi (Ne.symm hia))
  · exact step c0 c1 c2 hi ha hj hia hij (Ne.symm hja) (hst a ha) (symm _ _ (Ha i hi (Ne.symm hia)))

end Schubr
