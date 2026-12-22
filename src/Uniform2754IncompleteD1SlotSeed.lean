import Uniform2754IncompleteD1PackedInput
import Uniform2754IncompleteD1SlotNorm

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.D1.Fresh (foldNat foldNatSum slotNorm)
open _root_.Uniform2754.SideEval.Wide (digit vec digitVec)
set_option Elab.async false

def slotSeed (r : Row) (w k : ℕ) :=
  foldNat (fun c => slotNorm r.lanes c (seedMass r c k) <<< (c*w)) (r.lanes+1)

def seedFits (r : Row) (w : ℕ) :=
  (List.range (r.lanes+1)).all fun c =>
    (List.range (r.lanes+1)).all fun k =>
      decide (slotNorm r.lanes c (seedMass r c k) < 2^w)

theorem seedDigit {r : Row} {w : ℕ} (ok : seedFits r w = true)
    (k c : ℕ) (hk : k ≤ r.lanes) (hc : c ≤ r.lanes) :
    digit w c (slotSeed r w k) = slotNorm r.lanes c (seedMass r c k) := by
  have ready : slotSeed r w k =
      vec w (r.lanes+1) (fun j => slotNorm r.lanes j (seedMass r j k)) := by
    rw [slotSeed,foldNatSum,vec,_root_.Alias29.Radix.encode]
    apply sum_congr rfl
    intro j _
    rw [Nat.shiftLeft_eq,Nat.mul_comm j w,pow_mul]
  rw [ready]
  apply digitVec _ (Nat.lt_succ_of_le hc)
  simp only [seedFits,List.all_eq_true,List.mem_range,decide_eq_true_eq] at ok
  exact fun j hj => ok j hj k (Nat.lt_succ_of_le hk)

#print axioms seedDigit
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
