import Uniform2754LightWarmReceipt
import Uniform2754LightWarmRoot16Q20
import Uniform2754LightWarmRoot32Q20
import Uniform2754LightWarmRoot64Q20

/-! UNTESTED. Separate root checks from the five successor stages. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000
namespace BankLoad


open WarmCore.Intake.Light (rootClosed)
open _root_.Uniform2754.LightNumericBill (squareTail)

theorem warmRootQ20 (i : Fin 3) : rootClosed (traceSetup 19 (warmCuts 19) i) = true := by
  fin_cases i
  · exact warmRoot16Q20
  · exact warmRoot32Q20
  · exact warmRoot64Q20

def WarmTails : Prop :=
  ∀ t : Fin 28, 19 ≤ t.val → ∀ i : Fin 3,
    let s := traceSetup t (warmCuts t) i
    squareTail s 5 0 (s.state 1) = true

theorem warmPass_of_parts
    (roots : ∀ t : Fin 28, 20 ≤ t.val → ∀ i : Fin 3,
      rootClosed (traceSetup t (warmCuts t) i) = true)
    (tails : WarmTails) : WarmPass := by
  intro t ht i
  unfold reducedFlight
  apply Bool.and_eq_true.mpr
  refine ⟨?_, tails t ht i⟩
  by_cases h : 20 ≤ t.val
  · exact roots t h i
  have e : t = 19 := Fin.ext (show t.val = 19 by omega)
  subst t
  exact warmRootQ20 i

#print axioms warmPass_of_parts
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
