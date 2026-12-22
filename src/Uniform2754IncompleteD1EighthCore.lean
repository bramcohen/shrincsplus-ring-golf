import Uniform2754IncompleteD1MiddleCore

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def endLevel (s : State) :=
  (s.flags.testBit 3 || s.center != 0 || s.pending).toNat +
    (s.flags.testBit 2).toNat + (s.flags.testBit 1).toNat

def eighthEnd (r : Row) (z : ℕ × ℕ) (s : State) (a : ℕ) :=
  if a = 0 ∧ min z.1 (endLevel s) = z.2 then
    (if s.pending then (if rebate r 8 s then 5 else 18) else 4) *
    maskRate 8 8 true s.center .old s.marks * 2^(34-s.center)
  else 0

def eighthKernel (r : Row) (z : ℕ × ℕ) :=
  middleFold r 5 (middleFold r 6 (middleFold r 7 (eighthEnd r z)))

theorem endLevelCap (s : State) : endLevel s ≤ 3 := by
  have bit (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
  exact Nat.add_le_add (Nat.add_le_add (bit _) (bit _)) (bit _)

theorem eighthCap (r : Row) (z : ℕ × ℕ) :
    eighthKernel r z = eighthKernel r (min z.1 3,z.2) := by
  have same : eighthEnd r z = eighthEnd r (min z.1 3,z.2) := by
    funext s a
    simp only [eighthEnd,min_assoc,min_eq_right (endLevelCap s)]
  rw [eighthKernel,same]
  rfl

#print axioms eighthCap
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
