module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-!
# Real multiaffine polynomials and stability

A multiaffine polynomial on a finite set `U` of variables is given by its coefficients:
`c S` is the coefficient of `∏ v ∈ U \ S, z v`. The main result is the criterion of Brändén:
a real multiaffine polynomial, not zero, is stable if and only if all Rayleigh differences are `≥ 0`.
-/

@[expose] public section

open Finset Filter Topology

namespace Schubr

variable {V : Type*} [DecidableEq V]

def ev {R : Type*} [CommRing R] (c : Finset V → R) (U : Finset V) (z : V → R) : R :=
  ∑ S ∈ U.powerset, c S * ∏ v ∈ U \ S, z v

theorem sum_powerset_insert' {M : Type*} [AddCommMonoid M] {k : V} {U : Finset V} (hk : k ∉ U) (f : Finset V → M) :
    ∑ S ∈ (insert k U).powerset, f S = ∑ S ∈ U.powerset, f S + ∑ S ∈ U.powerset, f (insert k S) := by
  rw [powerset_insert, sum_union, sum_image]
  · intro S hS T hT h
    have hS' : k ∉ S := fun hh => hk (mem_powerset.1 hS hh)
    have hT' : k ∉ T := fun hh => hk (mem_powerset.1 hT hh)
    rw [← erase_insert hS', ← erase_insert hT']; exact congrArg (fun A => A.erase k) h
  · rw [disjoint_left]
    intro S hS hS2
    obtain ⟨T, _, rfl⟩ := mem_image.1 hS2
    exact hk (mem_powerset.1 hS (mem_insert_self k T))

/-- the coefficients of the part without the variable `k` -/
def sh {R : Type*} (k : V) (c : Finset V → R) : Finset V → R := fun S => c (insert k S)

section ring
variable {R : Type*} [CommRing R]

theorem ev_insert (c : Finset V → R) {k : V} {U : Finset V} (hk : k ∉ U) (z : V → R) :
    ev c (insert k U) z = z k * ev c U z + ev (sh k c) U z := by
  unfold ev sh
  rw [sum_powerset_insert' hk, mul_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine sum_congr rfl fun S hS => ?_
    have hkS : k ∉ S := fun h => hk (mem_powerset.1 hS h)
    rw [insert_sdiff_of_notMem _ hkS, prod_insert (fun h => hk (mem_sdiff.1 h).1)]; ring
  · refine sum_congr rfl fun S hS => ?_
    have : (insert k U : Finset V) \ (insert k S : Finset V) = U \ S := by
      rw [insert_sdiff_insert, sdiff_insert_of_notMem hk]
    rw [this]

theorem ev_congr {c d : Finset V → R} {U : Finset V} {z y : V → R}
    (h : ∀ S ⊆ U, c S = d S) (hz : ∀ v ∈ U, z v = y v) : ev c U z = ev d U y := by
  unfold ev
  refine sum_congr rfl fun S hS => ?_
  rw [h S (mem_powerset.1 hS), prod_congr rfl fun v hv => hz v (mem_sdiff.1 hv).1]

theorem ev_empty (c : Finset V → R) (z : V → R) : ev c ∅ z = c ∅ := by simp [ev]

theorem ev_lin (a : R) (c d : Finset V → R) (U : Finset V) (z : V → R) :
    ev (fun S => a * c S + d S) U z = a * ev c U z + ev d U z := by
  unfold ev; rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun S _ => by ring

theorem ev_update (c : Finset V → R) (U : Finset V) (k : V) (z : V → R) :
    ∃ p q : R, ∀ s, ev c U (Function.update z k s) = s * p + q := by
  by_cases hk : k ∈ U
  · refine ⟨ev c (U.erase k) z, ev (sh k c) (U.erase k) z, fun s => ?_⟩
    conv_lhs => rw [← insert_erase hk, ev_insert _ (notMem_erase k U)]
    have h : ∀ v ∈ U.erase k, Function.update z k s v = z v := fun v hv =>
      Function.update_of_ne (ne_of_mem_erase hv) _ _
    rw [Function.update_self, ev_congr (fun _ _ => rfl) h, ev_congr (fun _ _ => rfl) h]
  · refine ⟨0, ev c U z, fun s => ?_⟩
    have h : ∀ v ∈ U, Function.update z k s v = z v := fun v hv =>
      Function.update_of_ne (fun e => hk (by rw [← e]; exact hv)) _ _
    rw [ev_congr (fun _ _ => rfl) h]; ring

theorem ev_map {S : Type*} [CommRing S] (f : R →+* S) (c : Finset V → R) (U : Finset V) (z : V → R) :
    f (ev c U z) = ev (fun T => f (c T)) U (fun v => f (z v)) := by
  simp [ev, map_sum, map_prod]

/-- Rayleigh difference for the variables `i, j` outside `W` -/
def Dl (c : Finset V → R) (W : Finset V) (i j : V) (x : V → R) : R :=
  ev (sh j c) W x * ev (sh i c) W x - ev c W x * ev (sh i (sh j c)) W x

omit [CommRing R] in
theorem sh_comm (c : Finset V → R) (i j : V) : sh i (sh j c) = sh j (sh i c) := by
  funext S; simp only [sh]; rw [insert_comm]

theorem Dl_symm (c : Finset V → R) (W : Finset V) (i j : V) (x : V → R) : Dl c W i j x = Dl c W j i x := by
  unfold Dl; rw [sh_comm c i j]; ring

end ring

/-- the real polynomial at a complex point -/
noncomputable def evC (c : Finset V → ℝ) (U : Finset V) (z : V → ℂ) : ℂ := ev (fun S => (c S : ℂ)) U z

def Stable (c : Finset V → ℝ) (U : Finset V) : Prop := ∀ z : V → ℂ, (∀ v, 0 < (z v).im) → evC c U z ≠ 0

def Rayleigh (c : Finset V → ℝ) (U : Finset V) : Prop :=
  ∀ i ∈ U, ∀ j ∈ U, i ≠ j → ∀ x : V → ℝ, 0 ≤ Dl c ((U.erase i).erase j) i j x

theorem evC_insert (c : Finset V → ℝ) {k : V} {U : Finset V} (hk : k ∉ U) (z : V → ℂ) :
    evC c (insert k U) z = z k * evC c U z + evC (sh k c) U z := ev_insert _ hk z

theorem evC_real (c : Finset V → ℝ) (U : Finset V) (x : V → ℝ) :
    evC c U (fun v => (x v : ℂ)) = (ev c U x : ℝ) := (ev_map Complex.ofRealHom c U x).symm

theorem evC_congr {c d : Finset V → ℝ} {U : Finset V} {z y : V → ℂ}
    (h : ∀ S ⊆ U, c S = d S) (hz : ∀ v ∈ U, z v = y v) : evC c U z = evC d U y :=
  ev_congr (fun S hS => by rw [h S hS]) hz

theorem continuous_evC (c : Finset V → ℝ) (U : Finset V) : Continuous (evC c U) := by
  unfold evC ev; fun_prop

theorem continuous_ev (c : Finset V → ℝ) (U : Finset V) : Continuous (ev c U) := by
  unfold ev; fun_prop

theorem continuous_Dl (c : Finset V → ℝ) (W : Finset V) (i j : V) : Continuous (Dl c W i j) := by
  unfold Dl
  exact ((continuous_ev _ _).mul (continuous_ev _ _)).sub ((continuous_ev _ _).mul (continuous_ev _ _))

/-- the path `x + i ε` -/
noncomputable def up (x : V → ℝ) (e : ℝ) : V → ℂ := fun v => (x v : ℂ) + (e : ℂ) * Complex.I

omit [DecidableEq V] in
theorem up_im (x : V → ℝ) (e : ℝ) (v : V) : (up x e v).im = e := by simp [up]
omit [DecidableEq V] in
theorem up_zero (x : V → ℝ) : up x 0 = fun v => (x v : ℂ) := by funext v; simp [up]
omit [DecidableEq V] in
theorem continuous_up (x : V → ℝ) : Continuous (up x) := by unfold up; fun_prop

/-- the two-variable core: a real `A z w + B z + D w + F` with `B D < A F` keeps a zero in the open
upper half-plane under small perturbation of the coefficients -/
theorem two_var {a b d f : ℝ → ℂ} (ca : Continuous a) (cb : Continuous b) (cd : Continuous d)
    (cf : Continuous f) {A B D F : ℝ} (a0 : a 0 = A) (b0 : b 0 = B) (d0 : d 0 = D) (f0 : f 0 = F)
    (hD : B * D - A * F < 0) :
    ∃ e : ℝ, 0 < e ∧ ∃ w : ℂ, 0 < w.im ∧ w * (Complex.I * a e + b e) + (Complex.I * d e + f e) = 0 := by
  have hAB : 0 < A ^ 2 + B ^ 2 := by
    rcases eq_or_ne A 0 with hA | hA
    · rcases eq_or_ne B 0 with hB | hB
      · rw [hA, hB] at hD; simp at hD
      · positivity
    · positivity
  have hden : Complex.I * a 0 + b 0 ≠ 0 := by
    rw [a0, b0]; intro hh
    have h1 := congrArg Complex.re hh; have h2 := congrArg Complex.im hh
    simp at h1 h2; rw [h1, h2] at hAB; simp at hAB
  have cden : Continuous fun e => Complex.I * a e + b e := (continuous_const.mul ca).add cb
  have cnum : Continuous fun e => -(Complex.I * d e + f e) := ((continuous_const.mul cd).add cf).neg
  have cg : ContinuousAt (fun e => -(Complex.I * d e + f e) / (Complex.I * a e + b e)) 0 :=
    cnum.continuousAt.div cden.continuousAt hden
  have hg0 : 0 < (-(Complex.I * d 0 + f 0) / (Complex.I * a 0 + b 0)).im := by
    rw [a0, b0, d0, f0, Complex.div_im]
    have hn : Complex.normSq (Complex.I * (A : ℂ) + B) = A ^ 2 + B ^ 2 := by
      rw [Complex.normSq_apply]; simp; ring
    rw [hn]
    simp
    exact div_lt_div_of_pos_right (by nlinarith) hAB
  have e1 := (Complex.continuous_im.continuousAt.comp cg).eventually (lt_mem_nhds hg0)
  have e2 := cden.continuousAt.eventually_ne hden
  obtain ⟨e, ⟨h1, h2⟩, he⟩ :=
    (((e1.and e2).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and self_mem_nhdsWithin).exists
  refine ⟨e, he, _, h1, ?_⟩
  have := div_mul_cancel₀ (-(Complex.I * d e + f e)) h2
  linear_combination this

/-- Stable polynomials have nonnegative Rayleigh differences. -/
theorem Stable.rayleigh {c : Finset V → ℝ} {U : Finset V} (h : Stable c U) : Rayleigh c U := by
  intro i hi j hj hij x
  by_contra hneg
  push Not at hneg
  obtain ⟨W, hW⟩ : ∃ W, W = (U.erase i).erase j := ⟨_, rfl⟩
  rw [← hW] at hneg
  have hjW : j ∉ W := hW ▸ notMem_erase _ _
  have hiW : i ∉ W := fun hh => (notMem_erase i U) (mem_of_mem_erase (hW ▸ hh))
  have hU : U = insert i (insert j W) := by
    rw [hW, insert_erase (mem_erase.2 ⟨hij.symm, hj⟩), insert_erase hi]
  have hiW' : i ∉ insert j W := by simp [hij, hiW]
  have co : ∀ c : Finset V → ℝ, Continuous fun e => evC c W (up x e) := fun c =>
    (continuous_evC c W).comp (continuous_up x)
  have c0 : ∀ c : Finset V → ℝ, evC c W (up x 0) = (ev c W x : ℝ) := fun c => by rw [up_zero, evC_real]
  obtain ⟨e, he, w, hw, h0⟩ := two_var (co c) (co (sh j c)) (co (sh i c)) (co (sh i (sh j c)))
    (c0 _) (c0 _) (c0 _) (c0 _) hneg
  let z : V → ℂ := fun v => if v = i then w else if v = j then Complex.I else up x e v
  refine h z (fun v => ?_) ?_
  · simp only [z]; split_ifs
    · exact hw
    · simp
    · rw [up_im]; exact he
  · have hz : ∀ v ∈ W, z v = up x e v := fun v hv => by
      have h3 : v ≠ i := fun e => hiW (e ▸ hv)
      have h4 : v ≠ j := fun e => hjW (e ▸ hv)
      simp [z, h3, h4]
    have hc : ∀ c : Finset V → ℝ, evC c W z = evC c W (up x e) := fun c => evC_congr (fun _ _ => rfl) hz
    rw [hU, evC_insert _ hiW', evC_insert _ hjW, evC_insert _ hjW, hc, hc, hc, hc]
    have zi : z i = w := by simp [z]
    have zj : z j = Complex.I := by simp [z, hij.symm]
    rw [zi, zj, sh_comm c j i]
    exact h0

/-- a function that is a polynomial of degree at most two in each variable -/
def Quad (P : (V → ℂ) → ℂ) : Prop :=
  ∀ (k : V) (z : V → ℂ), ∃ α β γ : ℂ, ∀ s, P (Function.update z k s) = α * s ^ 2 + β * s + γ

theorem Quad.eq_zero [Fintype V] {P : (V → ℂ) → ℂ} (hP : Quad P)
    (h : ∀ x : V → ℝ, P (fun v => (x v : ℂ)) = 0) (z : V → ℂ) : P z = 0 := by
  suffices H : ∀ T : Finset V, ∀ z : V → ℂ, (∀ v ∉ T, (z v).im = 0) → P z = 0 from
    H univ z (fun v hv => absurd (mem_univ v) hv)
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro z hz
    have : z = fun v => (((z v).re : ℝ) : ℂ) := by
      funext v; apply Complex.ext <;> simp [hz v (notMem_empty v)]
    rw [this]; exact h _
  | insert k T hk ih =>
    intro z hz
    obtain ⟨α, β, γ, hs⟩ := hP k z
    have key : ∀ r : ℝ, α * (r : ℂ) ^ 2 + β * r + γ = 0 := fun r => by
      rw [← hs]
      refine ih _ fun v hv => ?_
      by_cases hvk : v = k
      · subst hvk; simp
      · rw [Function.update_of_ne hvk]; exact hz v (by simp [hvk, hv])
    have h0 := key 0; have h1 := key 1; have h2 := key (-1)
    push_cast at h0 h1 h2
    have hα : α = 0 := by linear_combination (h1 + h2) / 2 - h0
    have hβ : β = 0 := by linear_combination (h1 - h2) / 2
    have hγ : γ = 0 := by linear_combination h0
    have := hs (z k)
    rw [Function.update_eq_self] at this
    rw [this, hα, hβ, hγ]; ring

theorem Quad.ev (c : Finset V → ℝ) (U : Finset V) : ∀ (k : V) (z : V → ℂ), ∃ p q : ℂ, ∀ s,
    evC c U (Function.update z k s) = s * p + q := fun k z => ev_update _ U k z

theorem exists_real_ne {c : Finset V → ℝ} {U : Finset V} [Fintype V] {z : V → ℂ} (h : evC c U z ≠ 0) :
    ∃ x : V → ℝ, ev c U x ≠ 0 := by
  by_contra hh
  push Not at hh
  refine h (Quad.eq_zero (P := evC c U) (fun k z => ?_) (fun x => ?_) z)
  · obtain ⟨p, q, hs⟩ := Quad.ev c U k z
    exact ⟨0, p, q, fun s => by rw [hs]; ring⟩
  · rw [evC_real, hh]; simp

/-- multiaffine in the variable `k`, on the Rayleigh side -/
theorem Dl_mix (c : Finset V → ℝ) {W : Finset V} {k : V} (hk : k ∉ W) (i j : V) (α : ℝ) (x : V → ℝ) :
    Dl (fun S => α * c S + sh k c S) W i j x = Dl c (insert k W) i j (Function.update x k α) := by
  have hx : ∀ v ∈ W, Function.update x k α v = x v := fun v hv =>
    Function.update_of_ne (fun e => hk (by rw [← e]; exact hv)) _ _
  have key : ∀ d : Finset V → ℝ, ev d (insert k W) (Function.update x k α)
      = ev (fun S => α * d S + sh k d S) W x := fun d => by
    rw [ev_insert _ hk, ev_lin, Function.update_self, ev_congr (fun _ _ => rfl) hx,
      ev_congr (fun _ _ => rfl) hx]
  unfold Dl
  rw [key, key, key, key, sh_comm (sh j c) k i, sh_comm c k j, sh_comm c k i]
  rfl

theorem nonneg_lead {a b c : ℝ} (h : ∀ t : ℝ, 0 ≤ a * t ^ 2 + b * t + c) : 0 ≤ a := by
  by_contra ha
  push Not at ha
  have h1 := h (1 + (|b| + |c|) / (-a))
  have hm : 0 < -a := by linarith
  set T := 1 + (|b| + |c|) / (-a) with hT
  have hT1 : 1 ≤ T := by have : 0 ≤ (|b| + |c|) / (-a) := by positivity
                         linarith
  have h2 : -a * T = -a + (|b| + |c|) := by
    rw [hT, mul_add, mul_one, mul_div_cancel₀ _ hm.ne']
  have h3 : b * T ≤ |b| * T := mul_le_mul_of_nonneg_right (le_abs_self b) (by linarith)
  have h4 : c ≤ |c| * T := (le_abs_self c).trans (le_mul_of_one_le_right (abs_nonneg c) hT1)
  nlinarith

/-- **Brändén's criterion**: nonnegative Rayleigh differences give a stable polynomial or zero. -/
theorem stable_or_zero [Fintype V] (U : Finset V) : ∀ c : Finset V → ℝ, Rayleigh c U →
    Stable c U ∨ ∀ S ⊆ U, c S = 0 := by
  induction U using Finset.induction_on with
  | empty =>
    intro c _
    rcases eq_or_ne (c ∅) 0 with h | h
    · right; intro S hS; rw [subset_empty.1 hS, h]
    · left; intro z _; unfold evC; rw [ev_empty]; exact_mod_cast h
  | insert k U hk ih =>
    intro c hc
    have hW : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → ((insert k U).erase i).erase j = insert k ((U.erase i).erase j) := by
      intro i hi j hj _
      have h1 : k ≠ i := fun e => hk (by rw [e]; exact hi)
      have h2 : k ≠ j := fun e => hk (by rw [e]; exact hj)
      rw [erase_insert_of_ne h1, erase_insert_of_ne h2]
    have hkW : ∀ i j : V, k ∉ (U.erase i).erase j := fun i j h => hk (mem_of_mem_erase (mem_of_mem_erase h))
    -- the restrictions to `z k = α`
    have hmix : ∀ α : ℝ, Rayleigh (fun S => α * c S + sh k c S) U := by
      intro α i hi j hj hij x
      rw [Dl_mix c (hkW i j), ← hW i hi j hj hij]
      exact hc i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij _
    have hlead : Rayleigh c U := by
      intro i hi j hj hij x
      have h2 : ∀ α : ℝ, 0 ≤ Dl (fun S => α * c S + sh k c S) ((U.erase i).erase j) i j x :=
        fun α => hmix α i hi j hj hij x
      set W := (U.erase i).erase j
      have h3 : ∀ α : ℝ, Dl (fun S => α * c S + sh k c S) W i j x
          = Dl c W i j x * α ^ 2 + (ev (sh j c) W x * ev (sh i (sh k c)) W x + ev (sh j (sh k c)) W x * ev (sh i c) W x
            - ev c W x * ev (sh i (sh j (sh k c))) W x - ev (sh k c) W x * ev (sh i (sh j c)) W x) * α
            + Dl (sh k c) W i j x := by
        intro α
        unfold Dl
        have e : ∀ l : V, sh l (fun S => α * c S + sh k c S) = fun S => α * sh l c S + sh l (sh k c) S := fun _ => rfl
        have e2 : ∀ l m : V, sh l (sh m (fun S => α * c S + sh k c S)) =
          fun S => α * sh l (sh m c) S + sh l (sh m (sh k c)) S := fun _ _ => rfl
        rw [e2, e, e, ev_lin, ev_lin, ev_lin, ev_lin]; ring
      exact nonneg_lead fun α => (h2 α).trans_eq (h3 α)
    have hev : ∀ (α : ℝ) (z : V → ℂ), evC (fun S => α * c S + sh k c S) U z = α * evC c U z + evC (sh k c) U z := by
      intro α z
      have := ev_lin (α : ℂ) (fun S => (c S : ℂ)) (fun S => ((sh k c S : ℝ) : ℂ)) U z
      unfold evC; rw [← this]; exact ev_congr (fun S _ => by push_cast; rfl) (fun _ _ => rfl)
    rcases ih c hlead with hB | hB
    swap
    · -- `c` vanishes on `U`
      rcases ih _ (hmix 0) with h | h
      · left; intro z hz
        rw [evC_insert _ hk]
        have h1 := h z hz
        rw [hev] at h1
        have h2 : evC c U z = 0 := by
          unfold evC ev
          exact sum_eq_zero fun S hS => by simp only [hB S (mem_powerset.1 hS)]; simp
        rw [h2] at h1 ⊢; simpa using h1
      · right; intro S hS
        by_cases hkS : k ∈ S
        · have h1 := h (S.erase k) (fun v hv => (mem_insert.1 (hS (mem_of_mem_erase hv))).resolve_left (ne_of_mem_erase hv))
          simpa [sh, insert_erase hkS] using h1
        · exact hB S fun v hv => (mem_insert.1 (hS hv)).resolve_left fun e => hkS (e ▸ hv)
    left
    by_cases hz0 : ∃ α : ℝ, ∀ S ⊆ U, α * c S + sh k c S = 0
    · obtain ⟨α, hα⟩ := hz0
      intro z hz
      have h1 : (α : ℂ) * evC c U z + evC (sh k c) U z = 0 := by
        rw [← hev]; unfold evC ev
        exact sum_eq_zero fun S hS => by simp only [hα S (mem_powerset.1 hS)]; simp
      rw [evC_insert _ hk]
      have h2 : z k * evC c U z + evC (sh k c) U z = (z k - α) * evC c U z := by linear_combination h1
      rw [h2]
      refine mul_ne_zero (fun h => ?_) (hB z hz)
      have := congrArg Complex.im h
      simp at this; exact absurd this (hz k).ne'
    · push Not at hz0
      have hne : ∀ (α : ℝ) (z : V → ℂ), (∀ v, 0 < (z v).im) → (α : ℂ) * evC c U z + evC (sh k c) U z ≠ 0 := by
        intro α z hz
        rcases ih _ (hmix α) with h | h
        · rw [← hev]; exact h z hz
        · obtain ⟨S, hS, h'⟩ := hz0 α; exact absurd (h S hS) h'
      -- `g z = Im (A z * conj (B z))` has no zero on the upper half-planes
      let g : (V → ℂ) → ℝ := fun z => (evC (sh k c) U z * (starRingEnd ℂ) (evC c U z)).im
      have cg : Continuous g := Complex.continuous_im.comp
        ((continuous_evC _ _).mul (Complex.continuous_conj.comp (continuous_evC _ _)))
      have hg : ∀ z : V → ℂ, (∀ v, 0 < (z v).im) → g z ≠ 0 := by
        intro z hz h0
        set A := evC (sh k c) U z; set B := evC c U z
        have hBz : B ≠ 0 := hB z hz
        have hn : Complex.normSq B ≠ 0 := fun h => hBz (Complex.normSq_eq_zero.1 h)
        have hr : A * (starRingEnd ℂ) B = ((A * (starRingEnd ℂ) B).re : ℝ) := by
          apply Complex.ext
          · simp
          · rw [Complex.ofReal_im]; exact h0
        refine hne (-((A * (starRingEnd ℂ) B).re / Complex.normSq B)) z hz ?_
        change ((-((A * (starRingEnd ℂ) B).re / Complex.normSq B) : ℝ) : ℂ) * B + A = 0
        have hn' : ((Complex.normSq B : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn
        push_cast
        rw [← hr]
        have : B * (starRingEnd ℂ) B = (Complex.normSq B : ℝ) := Complex.mul_conj B
        field_simp
        linear_combination -A * this
      by_cases hpos : ∃ z : V → ℂ, (∀ v, 0 < (z v).im) ∧ g z < 0
      swap
      · push Not at hpos
        intro z hz h0
        rw [evC_insert _ hk] at h0
        have h1 := lt_of_le_of_ne (hpos z hz) (Ne.symm (hg z hz))
        have h2 : evC (sh k c) U z = -(z k * evC c U z) := by linear_combination h0
        have h3 : g z = -((z k).im * Complex.normSq (evC c U z)) := by
          simp only [g]; rw [h2]
          rw [show -(z k * evC c U z) * (starRingEnd ℂ) (evC c U z) = -(z k * (evC c U z * (starRingEnd ℂ) (evC c U z))) by ring,
            Complex.mul_conj]
          simp
        rw [h3] at h1
        have h4 : 0 < Complex.normSq (evC c U z) := Complex.normSq_pos.2 (hB z hz)
        nlinarith [mul_pos (hz k) h4]
      exfalso
      obtain ⟨w, hw, hgw⟩ := hpos
      -- `g < 0` everywhere
      have hneg : ∀ z : V → ℂ, (∀ v, 0 < (z v).im) → g z < 0 := by
        intro z hz
        by_contra hge
        push Not at hge
        let p : ℝ → V → ℂ := fun t v => (1 - t : ℝ) * w v + (t : ℝ) * z v
        have cp : Continuous fun t => g (p t) := cg.comp (by unfold p; fun_prop)
        have hp : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v, 0 < (p t v).im := by
          intro t ht v
          have : (p t v).im = (1 - t) * (w v).im + t * (z v).im := by
            simp only [p, Complex.add_im, Complex.im_ofReal_mul]
          rw [this]
          rcases eq_or_lt_of_le ht.1 with h | h
          · rw [← h]; simpa using hw v
          · have := mul_pos h (hz v); have := mul_nonneg (sub_nonneg.2 ht.2) (hw v).le; linarith
        have p0 : p 0 = w := by funext v; simp [p]
        have p1 : p 1 = z := by funext v; simp [p]
        obtain ⟨t, ht, h⟩ := intermediate_value_Icc (zero_le_one) cp.continuousOn
          (show (0 : ℝ) ∈ Set.Icc (g (p 0)) (g (p 1)) by rw [p0, p1]; exact ⟨hgw.le, hge⟩)
        exact hg _ (hp t ht) h
      have hle : ∀ z : V → ℂ, (∀ v, 0 ≤ (z v).im) → g z ≤ 0 := by
        intro z hz
        have h1 : Tendsto (fun e : ℝ => g (fun v => z v + (e : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 (g z)) := by
          have : Continuous fun e : ℝ => g (fun v => z v + (e : ℂ) * Complex.I) := cg.comp (by fun_prop)
          have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
          simpa using h
        refine le_of_tendsto h1 (eventually_mem_nhdsWithin.mono fun e he => (hneg _ fun v => ?_).le)
        have he : (0 : ℝ) < e := he
        simp; linarith [hz v]
      -- all Rayleigh differences with `k` vanish on the reals
      have hzero : ∀ i ∈ U, ∀ x : V → ℝ, Dl c (U.erase i) i k x = 0 := by
        intro i hi x
        have hiW := notMem_erase i U
        have hik : i ≠ k := fun e => hk (e ▸ hi)
        have h1 : 0 ≤ Dl c (U.erase i) i k x := by
          have := hc i (mem_insert_of_mem hi) k (mem_insert_self _ _) hik x
          rwa [show ((insert k U).erase i).erase k = U.erase i by
            rw [erase_insert_of_ne hik.symm, erase_insert (fun h => hk (mem_of_mem_erase h))]] at this
        have h2 := hle (Function.update (fun v => (x v : ℂ)) i ((x i : ℂ) + Complex.I)) (fun v => by
          by_cases h : v = i
          · subst h; simp
          · simp [h])
        have hx : ∀ v ∈ U.erase i, Function.update (fun v => (x v : ℂ)) i ((x i : ℂ) + Complex.I) v = (x v : ℂ) :=
          fun v hv => Function.update_of_ne (ne_of_mem_erase hv) _ _
        have h3 : ∀ d : Finset V → ℝ, evC d U (Function.update (fun v => (x v : ℂ)) i ((x i : ℂ) + Complex.I))
            = ((x i : ℂ) + Complex.I) * (ev d (U.erase i) x : ℝ) + (ev (sh i d) (U.erase i) x : ℝ) := by
          intro d
          conv_lhs => rw [← insert_erase hi, evC_insert _ hiW]
          rw [Function.update_self, evC_congr (fun _ _ => rfl) hx, evC_congr (fun _ _ => rfl) hx, evC_real, evC_real]
        have h4 : g (Function.update (fun v => (x v : ℂ)) i ((x i : ℂ) + Complex.I)) = Dl c (U.erase i) i k x := by
          simp only [g]; rw [h3, h3]; unfold Dl
          simp; ring
        rw [h4] at h2
        exact le_antisymm h2 h1
      -- hence also at complex points
      have hzeroC : ∀ i ∈ U, ∀ z : V → ℂ, evC (sh k c) (U.erase i) z * evC (sh i c) (U.erase i) z
          - evC c (U.erase i) z * evC (sh i (sh k c)) (U.erase i) z = 0 := by
        intro i hi
        refine Quad.eq_zero (P := fun z => evC (sh k c) (U.erase i) z * evC (sh i c) (U.erase i) z
          - evC c (U.erase i) z * evC (sh i (sh k c)) (U.erase i) z) (fun l z => ?_) (fun x => ?_)
        · obtain ⟨p1, q1, h1⟩ := Quad.ev (sh k c) (U.erase i) l z
          obtain ⟨p2, q2, h2⟩ := Quad.ev (sh i c) (U.erase i) l z
          obtain ⟨p3, q3, h3⟩ := Quad.ev c (U.erase i) l z
          obtain ⟨p4, q4, h4⟩ := Quad.ev (sh i (sh k c)) (U.erase i) l z
          exact ⟨p1 * p2 - p3 * p4, p1 * q2 + q1 * p2 - p3 * q4 - q3 * p4, q1 * q2 - q3 * q4,
            fun s => by simp only [h1, h2, h3, h4]; ring⟩
        · have := hzero i hi x
          unfold Dl at this
          simp only [evC_real]; exact_mod_cast this
      -- `A / B` is constant on the upper half-planes
      have hconst : ∀ z y : V → ℂ, (∀ v, 0 < (z v).im) → (∀ v, 0 < (y v).im) →
          evC (sh k c) U y * evC c U z = evC (sh k c) U z * evC c U y := by
        intro z y hz hy
        have step : ∀ (z : V → ℂ) (i : V) (s : ℂ), evC (sh k c) U (Function.update z i s) * evC c U z
            = evC (sh k c) U z * evC c U (Function.update z i s) := by
          intro z i s
          by_cases hi : i ∈ U
          · have hiW := notMem_erase i U
            have hx : ∀ v ∈ U.erase i, Function.update z i s v = z v :=
              fun v hv => Function.update_of_ne (ne_of_mem_erase hv) _ _
            have h3 : ∀ d : Finset V → ℝ, evC d U (Function.update z i s)
                = s * evC d (U.erase i) z + evC (sh i d) (U.erase i) z := by
              intro d
              conv_lhs => rw [← insert_erase hi, evC_insert _ hiW]
              rw [Function.update_self, evC_congr (fun _ _ => rfl) hx, evC_congr (fun _ _ => rfl) hx]
            have h4 : ∀ d : Finset V → ℝ, evC d U z
                = z i * evC d (U.erase i) z + evC (sh i d) (U.erase i) z := by
              intro d; conv_lhs => rw [← insert_erase hi, evC_insert _ hiW]
            rw [h3, h3, h4, h4]
            linear_combination (s - z i) * hzeroC i hi z
          · have hx : ∀ v ∈ U, Function.update z i s v = z v :=
              fun v hv => Function.update_of_ne (fun e => hi (by rw [← e]; exact hv)) _ _
            rw [evC_congr (fun _ _ => rfl) hx, evC_congr (fun _ _ => rfl) hx]
        have H : ∀ T : Finset V, evC (sh k c) U (fun v => if v ∈ T then y v else z v) * evC c U z
            = evC (sh k c) U z * evC c U (fun v => if v ∈ T then y v else z v) := by
          intro T
          induction T using Finset.induction_on with
          | empty => simp
          | insert i T hi ihT =>
            have he : (fun v => if v ∈ insert i T then y v else z v)
                = Function.update (fun v => if v ∈ T then y v else z v) i (y i) := by
              funext v
              by_cases h : v = i
              · subst h; simp
              · simp [Function.update_of_ne h, h]
            have h1 := step (fun v => if v ∈ T then y v else z v) i (y i)
            rw [← he] at h1
            have h2 : evC c U (fun v => if v ∈ T then y v else z v) ≠ 0 := hB _ fun v => by
              by_cases h : v ∈ T <;> simp [h, hy v, hz v]
            apply mul_right_cancel₀ h2
            linear_combination evC c U z * h1 + evC c U (fun v => if v ∈ insert i T then y v else z v) * ihT
        simpa using H univ
      -- so it is real, a contradiction
      obtain ⟨x, hx⟩ := exists_real_ne (hB (fun _ => Complex.I) (fun _ => by simp))
      have hlim : evC (sh k c) U (fun v => (x v : ℂ)) * evC c U (fun _ => Complex.I)
          = evC (sh k c) U (fun _ => Complex.I) * evC c U (fun v => (x v : ℂ)) := by
        have c1 : Continuous fun e : ℝ => evC (sh k c) U (up x e) * evC c U (fun _ => Complex.I) :=
          ((continuous_evC _ _).comp (continuous_up x)).mul continuous_const
        have c2 : Continuous fun e : ℝ => evC (sh k c) U (fun _ => Complex.I) * evC c U (up x e) :=
          continuous_const.mul ((continuous_evC _ _).comp (continuous_up x))
        have t1 := (c1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
        have t2 := (c2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
        rw [up_zero] at t1 t2
        refine tendsto_nhds_unique (t1.congr' ?_) t2
        exact eventually_mem_nhdsWithin.mono fun e he =>
          hconst _ _ (fun _ => by simp) (fun v => by rw [up_im]; exact he)
      rw [evC_real, evC_real] at hlim
      have h1 := hneg (fun _ => Complex.I) (fun _ => by simp)
      simp only [g] at h1
      set A := evC (sh k c) U (fun _ => Complex.I); set B := evC c U (fun _ => Complex.I)
      set a := ev (sh k c) U x; set b := ev c U x
      have h2 : A = ((a / b : ℝ) : ℂ) * B := by
        have : (b : ℂ) ≠ 0 := by exact_mod_cast hx
        push_cast; field_simp; linear_combination -hlim
      rw [h2, mul_assoc, Complex.mul_conj] at h1
      rw [← Complex.ofReal_mul, Complex.ofReal_im] at h1
      exact lt_irrefl _ h1

end Schubr
