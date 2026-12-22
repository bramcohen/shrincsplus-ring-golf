import Uniform2754IncompleteD1FifthData16
import Uniform2754IncompleteD1FifthData32
import Uniform2754IncompleteD1FifthData64

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide (digit)
set_option Elab.async false

def fifthData (u : ℕ) := if u = 16 then fifthData16 else if u = 32 then fifthData32 else fifthData64

theorem fifthTable {u : ℕ} (hu : u = 16 ∨ u = 32 ∨ u = 64) :
    fifthAudit u 28 (fifthData u) 29 = true := by
  rcases hu with rfl|rfl|rfl
  · exact fifthCheck16
  · exact fifthCheck32
  · exact fifthCheck64

theorem fifthZero {u : ℕ} (hu : u = 16 ∨ u = 32 ∨ u = 64) :
    digit 272 0 (fifthData u) = 0 := by
  rcases hu with rfl|rfl|rfl <;> decide +kernel

#print axioms fifthTable
#print axioms fifthZero
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
