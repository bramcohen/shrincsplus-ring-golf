import Uniform2754IncompleteD1QuietNumbers
import Uniform2754IncompleteD1QuietValue
import Uniform2754IncompleteD1MassPass

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.D1.Fresh (foldNatSum)
set_option Elab.async false

def quietBill (u q d : ℕ) (z : ℕ × ℕ) :=
  if z.1 ≤ q ∧ z.2 = 1 then quietTotalCost u q d z.1 else 0

theorem quietTermEq {r : Row} (hq : r.lanes ≤ 28) (lo : 1 < r.width) (hi : r.width ≤ 64)
    (last : r.last ≤ 3) {d : ℕ} (hd : r.last = d+1) {k j : ℕ} (hj : j ≤ k) (hk : k ≤ 28)
    (z : ℕ × ℕ) :
    (firstPaid r k j : ℚ) * unrestricted rankPrice r z (d+1) (firstTarget r k j) =
      if (k,1) = z then
        (↑(quietPaid r.width r.lanes k j * quietTail d 1 j (quietBit 0 k 0 j) 0 0) : ℚ) /
          2^quietExponent d else 0 := by
  by_cases h : k = 0
  · simp [firstPaid,quietPaid,h]
  have pos := Nat.pos_of_ne_zero h
  rw [quietFirst hq last (by omega) k j pos,quietValueEq lo hi last z pos
    (quietStart k j) (hj.trans hk) (by decide) (by omega : 1+d = r.last)]
  split
  · rw [mul_one,←mul_div_assoc,Nat.cast_mul]
    rfl
  rw [mul_zero,mul_zero]

theorem quietEvalEq {r : Row} (lo : 1 < r.width) (hi : r.width ≤ 64)
    (last : r.last ≤ 3) {d : ℕ} (hd : r.last = d+1) (hq : r.lanes ≤ 28) (z : ℕ × ℕ) :
    firstEval r (unrestricted rankPrice r z (d+1)) =
      (quietBill r.width r.lanes d z : ℚ) / 2^quietExponent d / r.lanes.factorial := by
  unfold firstEval
  apply congrArg (· / (r.lanes.factorial : ℚ))
  have eq (k) (hk : k ∈ range (r.lanes+1)) :
      (∑ j ∈ range (k+1), (firstPaid r k j : ℚ) *
        unrestricted rankPrice r z (d+1) (firstTarget r k j)) =
      if (k,1) = z then (quietTotalCost r.width r.lanes d k : ℚ) / 2^quietExponent d else 0 := by
    rw [sum_congr rfl (fun j hj => quietTermEq hq lo hi last hd
      (Nat.le_of_lt_succ (mem_range.mp hj)) ((Nat.le_of_lt_succ (mem_range.mp hk)).trans hq) z)]
    split
    · simp only [quietTotalCost,foldNatSum,Nat.cast_sum,sum_div]
    · simp
  rw [sum_congr rfl eq]
  rcases z with ⟨a,b⟩
  by_cases hb : b = 1
  · subst b
    simp [quietBill,mem_range,ite_div]
  simp [quietBill,hb,Ne.symm hb]

#print axioms quietEvalEq
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
