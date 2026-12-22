import Uniform2754LightThreeBaseline
import Uniform2754LightThreePaid
import Uniform2754LightFlatRun

/-! UNTESTED. The interior bills need at most four steps after the initial two-group transition. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad

def flatMenuAt (i : Fin 3) (n : ℕ) :=
  FitMenu.flatRun (Event.width i) ((three threeFlat).base i) n

theorem flatMenuAt_eq (i : Fin 3) (n : ℕ) :
    flatMenuAt i n = threeBaseline.r i (n+1) := by
  have neutral (m g j : ℕ) (_ : j < 4) : (three threeFlat).base i m g j = S := by
    change max 1 S = S
    decide
  rw [flatMenuAt, FitMenu.flatRun_eq _ _ neutral]
  change _ = threeComputed threeFlat i (n+1)
  rw [threeComputed, if_neg (by omega)]

def flatCharge (b : ℕ) (i : Fin 3) :=
  let A := (three threeFlat).inputs 2
  let u := Event.width i
  (prefixAmount 3 (A.ordinary i (b-1)) (A.wild i (b-1))
    (FitMenu.sparsePass u b 3 (flatMenuAt i (5-b)) false false),
    2^192 * advanceUnit u b 3 (H 3))

theorem flatCharge_eq (b : ℕ) (hb : 1 ≤ b) (lt : b ≤ 5) (i : Fin 3) :
    flatCharge b i = threeCharge threeFlat threeBaseline b i := by
  simp only [flatCharge, FitMenu.sparsePass_ticket, flatMenuAt_eq,
    show 5-b+1 = 6-b by omega, threeCharge, if_neg (show b ≠ 0 by omega),
    if_neg (show b ≠ 6 by omega)]

#print axioms flatMenuAt_eq
#print axioms flatCharge_eq
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
