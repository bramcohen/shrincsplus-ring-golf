import Init

namespace Uniform2754.D1.Packed
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option Elab.async false

/-- One running numerator for each price from 5/1000 to 9/1000. -/
structure Prices where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat

def fee (x : Prices) (p : Nat) :=
  match p with
  | 5 => x.a
  | 6 => x.b
  | 7 => x.c
  | 8 => x.d
  | _ => x.e

def bump (m y p : Nat) := max m ((1000*y+p-1)/p)
def nextPrices (m : Nat) (x : Prices) : Prices :=
  ⟨bump m x.a 5, bump m x.b 6, bump m x.c 7, bump m x.d 8, bump m x.e 9⟩

/-- A term stores the price index, the common-scale quote and a marker bound. -/
def dots (x : Prices) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, w =>
    fee x (w%16) * (w/16%2^192) * (w/2^196%2^224) + dots x n (w/2^420)

/-- Descend from count q to two, updating all five premiums once per count. -/
def loop : Nat → Nat → Nat → Prices → Nat
  | 0, _, _, _ => 0
  | n+1, a, r, x =>
    let y := nextPrices (a%2^352) x
    let len := r%8
    dots y len (r/8) + loop n (a/2^352) (r/2^(3+420*len)) y

def zero : Prices := ⟨0,0,0,0,0⟩

theorem nextFee (x : Prices) (m p : Nat) :
    fee (nextPrices m x) p = bump m (fee x p) (if 5 ≤ p ∧ p ≤ 9 then p else 9) := by
  by_cases h : 5 ≤ p ∧ p ≤ 9
  · rw [if_pos h]
    have : p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [if_neg h]
  unfold fee
  split <;> first | omega | rfl

theorem bumpBound (m y p : Nat) (hp : 0 < p) :
    1000*y ≤ bump m y p * p := by
  have le := Nat.mod_lt (1000*y+p-1) hp
  have eq := Nat.mod_add_div (1000*y+p-1) p
  unfold bump
  refine Nat.le_trans ?_ (Nat.mul_le_mul_right p (Nat.le_max_right _ _))
  rw [Nat.mul_comm _ p]
  omega

#print axioms nextFee
#print axioms bumpBound
end Uniform2754.D1.Packed
