import Uniform2754IncompleteD1FifthValue
import Uniform2754IncompleteD1FifthCollect
import Uniform2754IncompleteD1JumpRun

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.D1.Fresh (foldNatSum)
open _root_.Uniform2754.SideEval.Wide.Thinning (mass)
set_option Elab.async false

theorem fifthPart (r : Row) (c : ℕ) (f : ℕ → ℕ) (a : ℚ) :
    (∑ i ∈ range (r.lanes+1), (mass r.lanes (jumpFields jumpTable r c) i : ℚ) *
      ((f i : ℚ) / 2^202 * a)) = (fifthSum r.width r.lanes c f : ℚ) / 2^202 * a := by
  rw [fifthSum,foldNatSum,Nat.cast_sum,sum_div,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [Nat.cast_mul,←mul_assoc,←mul_div_assoc]
  rfl

theorem fifthEval {r : Row} (lo : 1 < r.width) (hi : r.width ≤ 64) (hl : r.last = 5)
    (hq : r.lanes ≤ 28) (a b : ℕ) (ha : a ≤ r.lanes) :
    jumpMatrix r (unrestricted rankPrice r (a,b) (r.last-3)) =
      ((if b = min a 1 then fifthTotalCost r.width r.lanes a else 0 : ℕ) : ℚ) /
        2^202 / r.lanes.factorial := by
  rw [jumpMatrix,matrixEval]
  apply congrArg (· / (r.lanes.factorial : ℚ))
  have per (c : ℕ) :
      (∑ i ∈ range (r.lanes+1), (mass r.lanes (jumpFields jumpTable r c) i : ℚ) *
        unrestricted rankPrice r (a,b) (r.last-3) (jumpOut r c i)) =
      (fifthSum r.width r.lanes c fifthStay : ℚ) / 2^202 *
        (if (c,min c 1) = (a,b) then 1 else 0) +
      (fifthSum r.width r.lanes c (fifthWait r.width r.lanes c) : ℚ) / 2^202 *
        (if (c+2,1) = (a,b) then 1 else 0) := by
    rw [←fifthPart r c fifthStay,←fifthPart r c (fifthWait r.width r.lanes c),←sum_add_distrib]
    apply sum_congr rfl
    intro i h
    rw [fifthValue lo hi hl c i ((Nat.le_of_lt_succ (mem_range.mp h)).trans hq),mul_add]
  rw [sum_congr rfl (fun c _ => per c),fifthCollect _ _ _ ha
    (fun c => (fifthSum r.width r.lanes c fifthStay : ℚ) / 2^202)
    (fun c => (fifthSum r.width r.lanes c (fifthWait r.width r.lanes c) : ℚ) / 2^202)]
  split
  · rw [fifthTotalCost,Nat.cast_add,add_div]
    split <;> simp
  simp

#print axioms fifthEval
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
