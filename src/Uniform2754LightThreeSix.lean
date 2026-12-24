import Uniform2754LightThreePaid
import Uniform2754LightThreeExactRatio

/-! UNTESTED. The last stage of load three (`b = 6`) does not depend on the bases or on the chain data:
the prefix counts come from the saved cuts only. `threeCharge_six` equals `threeRatioSix`, which is the same
for every base (`threeRatioSix_indep`), so the three checks `sixChecks a` use one fixed base and the supplied
ceilings `a`, and `sixRow_of_checks` gives the row for every base and chain data. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad

theorem threeCharge_six (base : Fin 3 → ℕ → Menu) (D : ThreeChainData base) (i : Fin 3) :
    threeCharge base D 6 i = threeRatioSix base i := by
  simp only [threeCharge, if_neg (by decide : ¬ (6 : ℕ) = 0), if_pos rfl, ↓reduceIte]

theorem threeRatioSix_indep (base base' : Fin 3 → ℕ → Menu) (i : Fin 3) :
    threeRatioSix base i = threeRatioSix base' i := rfl

def sixBase : Fin 3 → ℕ → Menu := fun _ _ _ _ => S

def sixChecks (a : Fin 3 → ℕ) : Bool :=
  rowOk (threeRatioSix sixBase 0) (billWeight 2 0) (stagePair 6) (a 0) &&
  rowOk (threeRatioSix sixBase 1) (billWeight 2 1) (stagePair 6) (a 1) &&
  rowOk (threeRatioSix sixBase 2) (billWeight 2 2) (stagePair 6) (a 2)

theorem sixRow_of_checks (a : Fin 3 → ℕ) (ok : sixChecks a = true)
    (base : Fin 3 → ℕ → Menu) (D : ThreeChainData base) (i : Fin 3) :
    rowOk (threeCharge base D 6 i) (billWeight 2 i.val) (stagePair 6) (a i) = true := by
  simp only [sixChecks, Bool.and_eq_true] at ok
  obtain ⟨⟨c0, c1⟩, c2⟩ := ok
  rw [threeCharge_six, threeRatioSix_indep base sixBase]
  fin_cases i
  · exact c0
  · exact c1
  · exact c2

#print axioms threeCharge_six
#print axioms threeRatioSix_indep
#print axioms sixRow_of_checks
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
