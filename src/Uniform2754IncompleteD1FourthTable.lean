import Uniform2754IncompleteD1FourthData16
import Uniform2754IncompleteD1FourthData32
import Uniform2754IncompleteD1FourthData64

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def fourthData (u : ℕ) := if u = 16 then fourthData16 else if u = 32 then fourthData32 else fourthData64

theorem fourthTable {u : ℕ} (hu : u = 16 ∨ u = 32 ∨ u = 64) :
    fourthAudit u 28 (fourthData u) 58 = true := by
  rcases hu with rfl|rfl|rfl
  · exact fourthCheck16
  · exact fourthCheck32
  · exact fourthCheck64

#print axioms fourthTable
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
