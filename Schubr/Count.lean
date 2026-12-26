module

public import Schubr.Kernel

@[expose] public section

open Matrix Finset

namespace Schubr
/-! ### Counting: 1680 linear extensions, 504 with a negative product on each square, 152 with both. -/

theorem sumTo_eq (g : ℕ → ℕ) (n : ℕ) : sumTo g n = ∑ i : Fin n, g i := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => rw [sumTo, ih, Fin.sum_univ_castSucc]; simp

def vals {n : ℕ} (l : Equiv.Perm (Fin n)) : List ℕ := List.ofFn fun i => (l i : ℕ)

theorem permSum_eq (n : ℕ) (f : List ℕ → ℕ) : permSum n f = ∑ l : Equiv.Perm (Fin n), f (vals l) := by
  induction n generalizing f with
  | zero => simp [permSum, vals]
  | succ n ih =>
    rw [permSum, sumTo_eq, ← Equiv.Perm.decomposeFin.symm.sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun p _ => ?_
    rw [ih]
    refine sum_congr rfl fun e _ => ?_
    congr 1
    simp only [vals, List.ofFn_succ, List.map_ofFn, Equiv.Perm.decomposeFin_symm_apply_zero]
    congr 2
    funext i
    simp only [Function.comp, push, Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_apply_def, Fin.succ_ne_zero, ite_false]
    by_cases h : (e i).succ = p
    · have : ((e i : ℕ) + 1 = p) := by rw [← h]; simp
      simp [h, this]
    · have : ¬ ((e i : ℕ) + 1 = p) := fun h' => h (Fin.ext (by simpa using h'))
      simp [h, this]

theorem blt_fin (x y : Fin 8) : Nat.blt x y = decide (x < y) := by
  rw [Bool.eq_iff_iff]; simp [Nat.blt_eq]

theorem pack_vals (l : Equiv.Perm (Fin 8)) : pack (vals l) =
    (if lin l = true then 1 else 0) + 100000 * (if (lin l && c1 l) = true then 1 else 0)
      + 10000000000 * (if (lin l && c2 l) = true then 1 else 0)
      + 1000000000000000 * (if (lin l && (c1 l && c2 l)) = true then 1 else 0) := by
  have h : vals l = [(l 0 : ℕ), (l 1 : ℕ), (l 2 : ℕ), (l 3 : ℕ), (l 4 : ℕ), (l 5 : ℕ), (l 6 : ℕ), (l 7 : ℕ)] := by
    simp [vals, List.ofFn_succ]
  have hl : (Nat.blt (l 0) (l 4) && (Nat.blt (l 4) (l 1) && Nat.blt (l 1) (l 5))) = lin l := by
    simp only [blt_fin, lin, Bool.and_assoc]
  rw [h]
  simp only [pack, hl]
  simp only [blt_fin]
  change (match lin l with
    | false => 0
    | true => 1 + 100000 * (c1 l).toNat + 10000000000 * (c2 l).toNat
        + 1000000000000000 * ((c1 l).toNat * (c2 l).toNat)) = _
  cases lin l <;> cases c1 l <;> cases c2 l <;> rfl

theorem unpack {α : Type*} [Fintype α] (hα : Fintype.card α ≤ 40320) (f : α → ℕ) (p q r t : α → Bool)
    (hf : ∀ l, f l = (if p l = true then 1 else 0) + 100000 * (if q l = true then 1 else 0)
      + 10000000000 * (if r l = true then 1 else 0) + 1000000000000000 * (if t l = true then 1 else 0))
    (N : ℕ) (h : ∑ l, f l = N) (hN : N = 152005040050401680) :
    (univ.filter fun l => p l = true).card = 1680 ∧ (univ.filter fun l => q l = true).card = 504 ∧
    (univ.filter fun l => r l = true).card = 504 ∧ (univ.filter fun l => t l = true).card = 152 := by
  have hb : ∀ s : Finset α, s.card ≤ 40320 := fun s => (card_le_univ s).trans hα
  have h1 := hb (univ.filter fun l => p l = true)
  have h2 := hb (univ.filter fun l => q l = true)
  have h3 := hb (univ.filter fun l => r l = true)
  have h4 := hb (univ.filter fun l => t l = true)
  have e : ∑ l, f l = (univ.filter fun l => p l = true).card + 100000 * (univ.filter fun l => q l = true).card
      + 10000000000 * (univ.filter fun l => r l = true).card
      + 1000000000000000 * (univ.filter fun l => t l = true).card := by
    simp only [hf, sum_add_distrib, ← mul_sum, card_filter]
  omega

theorem cards : (univ.filter fun l : Equiv.Perm (Fin 8) => lin l = true).card = 1680 ∧
    (univ.filter fun l : Equiv.Perm (Fin 8) => (lin l && c1 l) = true).card = 504 ∧
    (univ.filter fun l : Equiv.Perm (Fin 8) => (lin l && c2 l) = true).card = 504 ∧
    (univ.filter fun l : Equiv.Perm (Fin 8) => (lin l && (c1 l && c2 l)) = true).card = 152 :=
  unpack (by rw [Fintype.card_perm, Fintype.card_fin]; norm_num [Nat.factorial])
    (fun l => pack (vals l)) lin (fun l => lin l && c1 l) (fun l => lin l && c2 l)
    (fun l => lin l && (c1 l && c2 l)) pack_vals (permSum 8 pack) (permSum_eq 8 pack).symm permSum_pack

end Schubr
