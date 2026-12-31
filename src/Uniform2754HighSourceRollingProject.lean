import Uniform2754HighSourceRollingSeal
import Uniform2754HighSourceJointCalculation
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
local instance : DecidableEq Joint.Entry := Classical.typeDecidableEq Joint.Entry
def sectionOf (H k h d : ℕ) := ((range (h+1)) ×ˢ (range (h+1))).filter
 fun z => z.1+z.2≤h ∧ k+h+d≤H
def readAt (T : Table) (k h d : ℕ) (z : ℕ × ℕ) : Joint.Entry :=
 ⟨z.1,z.2,T ⟨k,h-z.1-z.2,z.1,z.2,d⟩⟩
def project (T : Table) (H k : ℕ) : Joint.Stream :=
 fun h d => (sectionOf H k h d).image (readAt T k h d)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
