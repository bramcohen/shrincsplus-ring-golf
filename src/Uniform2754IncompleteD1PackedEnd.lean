import Uniform2754IncompleteD1PackedRoot
import Uniform2754IncompleteD1PackedDate
import Uniform2754IncompleteD1ExactLayer

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def packedClass (w : ℕ) (xs : List PackedRow) :=
  xs.map (fun p => (masked p.state {}, p.rootMass w))

theorem packedClassEq (w : ℕ) (xs : List PackedRow) (z : ℕ × ℕ) :
    dateValue 0 w (payout z) xs = (classCost z (packedClass w xs) : ℚ) := by
  rw [←classValue]
  induction xs with
  | nil => simp [dateValue,packedClass,value]
  | cons x xs ih =>
    simp only [packedClass,List.map_cons,value_cons,dateValue,List.sum_cons,PackedRow.rootEq] at ih ⊢
    rw [ih]

#print axioms packedClassEq
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
