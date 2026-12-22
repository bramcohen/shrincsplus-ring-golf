import Uniform2754LightThreeSix
import Uniform2754LightSparsePass

/-! UNTESTED. The prefix counts depend only on the saved cuts. Each test takes one menu and one allowance. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad

def middleCharge (b : ℕ) (i : Fin 3) (p : Menu) :=
  let A := (three sixBase).inputs 2
  let u := Event.width i
  (prefixAmount 3 (A.ordinary i (b-1)) (A.wild i (b-1))
    (FitMenu.sparsePass u b 3 p false false),
    2^192 * advanceUnit u b 3 (H 3))

def middleCheck (b : ℕ) (i : Fin 3) (p : Menu) (a : ℕ) :=
  rowOk (middleCharge b i p) (billWeight 2 i.val) (stagePair b) a

theorem middleCheck_iff (base : Fin 3 → ℕ → Menu) (D : ThreeChainData base)
    (b : ℕ) (lo : 1 ≤ b) (hi : b ≤ 5) (i : Fin 3) (a : ℕ) :
    middleCheck b i (D.r i (6-b)) a = true ↔
      rowOk (threeCharge base D b i) (billWeight 2 i.val) (stagePair b) a = true := by
  have eq : middleCharge b i (D.r i (6-b)) = threeCharge base D b i := by
    simp only [middleCharge, FitMenu.sparsePass_ticket, threeCharge,
      if_neg (show b ≠ 0 by omega), if_neg (show b ≠ 6 by omega)]
    <;> rfl
  rw [middleCheck, eq]

#print axioms middleCheck_iff
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
