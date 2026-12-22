import Uniform2754LightBillFold
import Uniform2754LightWeightPass

/-! UNTESTED. Keep the original singleton term outside the physical range so functions agree even on unchecked inputs. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

def foldedPass (u b q : ℕ) (T W : WeightTable) (w : Window) :=
  let f := fun n => _root_.Uniform2754.LightCost.sumTo (fun e =>
    let a := T (firstZero w) n e
    if a = 0 then 0 else a * W (weightKey q n w) n e) (n+1)
  if w.k+w.x ≤ q then
    _root_.Uniform2754.LightBillFold.bill (den u b) (16*radix b) q w.k w.x f
  else (den u b)^q * (16*radix b)^(q-w.k) * f 0

theorem foldedPass_eq (u b q : ℕ) (T W : WeightTable) :
    foldedPass u b q T W = pairedPass u b q T W := by
  funext w
  by_cases size : w.k+w.x ≤ q
  · simp only [foldedPass, if_pos size, _root_.Uniform2754.LightBillFold.bill_eq _ _ _ _ _ _ size,
      pairedPass]
  · have zero : q-w.k-w.x = 0 := by omega
    simp only [foldedPass, if_neg size, pairedPass, zero, _root_.Uniform2754.LightCost.sumTo, Nat.sub_zero, Nat.add_zero,
      Nat.zero_add]

#print axioms foldedPass_eq
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
