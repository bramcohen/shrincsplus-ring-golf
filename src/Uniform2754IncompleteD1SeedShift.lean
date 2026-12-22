import Uniform2754IncompleteD1SlotSeed
import Uniform2754IncompleteD1ThinHorner

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.D1.Fresh (slotNorm foldNatSum)
open _root_.Uniform2754.SideEval.Wide (digit Below vec vecBelow scaleLane)
set_option Elab.async false

def seedShift (r : Row) (w k : ℕ) := slotSeed r w k <<< (28-k)

theorem seedBelow {r : Row} {b w : ℕ} (ok : seedFits r b = true) (pad : b ≤ w)
    (k : ℕ) (hk : k ≤ r.lanes) :
    Below w (2^b) (slotSeed r w k) := by
  have ready : slotSeed r w k =
      vec w (r.lanes+1) (fun j => slotNorm r.lanes j (seedMass r j k)) := by
    rw [slotSeed,foldNatSum,vec,_root_.Alias29.Radix.encode]
    apply sum_congr rfl
    intro j _
    rw [Nat.shiftLeft_eq,Nat.mul_comm j w,pow_mul]
  rw [ready]
  apply vecBelow pad
  simp only [seedFits,List.all_eq_true,List.mem_range,decide_eq_true_eq] at ok
  exact fun j hj => ok j hj k (Nat.lt_succ_of_le hk)

theorem seedShiftRead {r : Row} {b w : ℕ} (ok : seedFits r b = true) (pad : b+28 ≤ w)
    (k : ℕ) (hk : k ≤ r.lanes) :
    Below w (2^(b+28)) (seedShift r w k) ∧
    ∀ c, digit w c (seedShift r w k) = 2^(28-k) * digit w c (slotSeed r w k) := by
  have cap (c : ℕ) : 2^(28-k) * digit w c (slotSeed r w k) < 2^(b+28) := by
    rw [pow_add,Nat.mul_comm (2^b)]
    refine lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
      (by decide) (Nat.sub_le 28 k))) ?_
    exact Nat.mul_lt_mul_of_pos_left (seedBelow ok (by omega : b ≤ w) k hk c) (by positivity)
  rw [seedShift,Nat.shiftLeft_eq,Nat.mul_comm]
  have eq := scaleLane (fun c => (cap c).trans_le (Nat.pow_le_pow_right (by decide) pad))
  exact ⟨fun c => by rw [eq]; exact cap c,eq⟩

#print axioms seedShiftRead
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
