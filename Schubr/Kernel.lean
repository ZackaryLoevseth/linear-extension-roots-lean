module

public import Schubr.Defs

@[expose] public section

open Matrix Finset

namespace Schubr
/-! The one large computation: `permSum` runs through all permutations by their value lists, so that
the kernel can evaluate the sum. -/

/-- shift past `0` and swap `0` with `p` -/
def push (p y : ℕ) : ℕ := if y + 1 = p then 0 else y + 1

def sumTo (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sumTo g k + g k

/-- sum of `f` over the value lists of all permutations of `Fin n` -/
def permSum : (n : ℕ) → (List ℕ → ℕ) → ℕ
  | 0, f => f []
  | n + 1, f => sumTo (fun p => permSum n fun L => f (p :: L.map (push p))) (n + 1)

/-- the four indicators of a value list, packed in base `10^5` -/
def pack : List ℕ → ℕ
  | [x0, x1, x2, x3, x4, x5, x6, x7] =>
    match Nat.blt x0 x4 && (Nat.blt x4 x1 && Nat.blt x1 x5) with
    | false => 0
    | true =>
      let a := ((Nat.blt x0 x1 ^^ Nat.blt x1 x2) ^^ (Nat.blt x2 x3 ^^ Nat.blt x3 x0)).toNat
      let b := ((Nat.blt x4 x5 ^^ Nat.blt x5 x6) ^^ (Nat.blt x6 x7 ^^ Nat.blt x7 x4)).toNat
      1 + 100000 * a + 10000000000 * b + 1000000000000000 * (a * b)
  | _ => 0

theorem permSum_pack : permSum 8 pack = 152005040050401680 := by decide +kernel


end Schubr
