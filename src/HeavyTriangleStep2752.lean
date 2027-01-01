import HeavyTriangleDigit2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Packed.Triangle

def atCell (B x c r : ℕ) :=
  if c+r ≤ 4 then digit B x (place c r) else 0

def start (B : ℕ) := encode B 25 input

theorem start_bound {B : ℕ} (h : 2^57 < B) : Bounded B (start B) (2^57) := by
  intro i
  rw [start,digit_encode (by omega : 0 < B) _ _ (fun j _ => (input_le j).trans_lt h)]
  split
  · exact input_le _
  · exact Nat.zero_le _

theorem start_eq {B : ℕ} (h : 2^57 < B) (c r : ℕ) :
    atCell B (start B) c r = num44 c r := by
  by_cases le : c+r ≤ 4
  · rw [atCell,if_pos le,start,digit_encode (by omega : 0 < B) _ _
      (fun j _ => (input_le j).trans_lt h),if_pos (show place c r < 25 by unfold place; omega),
      input_eq le]
  simp [atCell,num44,le]

theorem update {B u x : ℕ} {m : Mix} (pos : 0 < B) (h : m.small)
    (old : Bounded B x u) (fit : u*4096 < B) (c r : ℕ) :
    atCell B (advance B m x) c r =
      m.combine (atCell B x c r) (atCell B x c (r+1)) (atCell B x (c+1) r) := by
  by_cases le : c+r ≤ 4
  · rw [atCell,if_pos le,(advance_spec pos h old fit).2 _ (by unfold place; omega)]
    by_cases lt : c+r < 4
    · have a : 5 ≤ place c r := by unfold place; omega
      have b : 6 ≤ place c r := by unfold place; omega
      have d : place c r - 5 = place c (r+1) := by unfold place; omega
      have e : place c r - 6 = place (c+1) r := by unfold place; omega
      simp only [atCell,if_pos le,if_pos a,if_pos b,d,e,if_pos (show c+(r+1) ≤ 4 by omega),
        if_pos (show c+1+r ≤ 4 by omega)]
    · have a : ¬ 5 ≤ place c r := by unfold place; omega
      have b : ¬ 6 ≤ place c r := by unfold place; omega
      simp only [atCell,if_pos le,if_neg a,if_neg b,if_neg (show ¬ c+(r+1) ≤ 4 by omega),
        if_neg (show ¬ c+1+r ≤ 4 by omega)]
  simp [atCell,Mix.combine,le,show ¬ c+(r+1) ≤ 4 by omega,show ¬ c+1+r ≤ 4 by omega]

#print axioms start_bound
#print axioms start_eq
#print axioms update
end Packed.Triangle
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
