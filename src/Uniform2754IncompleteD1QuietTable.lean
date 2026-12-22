import Uniform2754IncompleteD1QuietData16_2
import Uniform2754IncompleteD1QuietData16_3
import Uniform2754IncompleteD1QuietData32_2
import Uniform2754IncompleteD1QuietData32_3
import Uniform2754IncompleteD1QuietData64_2
import Uniform2754IncompleteD1QuietData64_3

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def quietData (u last : ℕ) :=
  if u = 16 then (if last = 2 then quietData16_2 else quietData16_3) else
  if u = 32 then (if last = 2 then quietData32_2 else quietData32_3) else
  if last = 2 then quietData64_2 else quietData64_3

theorem quietTable {u last : ℕ} (hu : u = 16 ∨ u = 32 ∨ u = 64) (hl : last = 2 ∨ last = 3) :
    quietAudit u 28 (last-1) (quietData u last) 29 = true := by
  rcases hu with rfl|rfl|rfl <;> rcases hl with rfl|rfl
  · exact quietCheck16_2
  · exact quietCheck16_3
  · exact quietCheck32_2
  · exact quietCheck32_3
  · exact quietCheck64_2
  · exact quietCheck64_3

#print axioms quietTable
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
