import Uniform2754WarmNumerals
import Uniform2754ChainWarmProofTraceLagFuse
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)
open PhysicalSum.ChainRim.Temperature (jointValid Current)

set_option maxHeartbeats 2000000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536
open Wide.History2754.Draws

namespace Forward.RoundedRates.Direct.Inverse.Frames
open Send.Sleep
set_option maxHeartbeats 60000000

/- Normalize the three rational weights to a common rate. Dividing
the integer numerators by their gcd gives primitive integral units. -/
private def widthEntry (i : Fin 28) (field : ℕ) : ℕ :=
  let w := RoundedRates.weight i
  let den := (w 0).den * (w 1).den * (w 2).den
  let scaled := fun a => ((w a) * den).num.toNat
  let g := Nat.gcd (scaled 0) (Nat.gcd (scaled 1) (scaled 2))
  let rate := (g : ℚ) / den
  match field with
  | 0 => rate.num.toNat
  | 1 => rate.den
  | _ => scaled ⟨(field-2)%3, by omega⟩ / g

private def widths : Array ℕ := warmArray% 105 (fun j =>
  widthEntry ⟨(j/5+7)%28, by omega⟩ (j%5))

private def component (i : Fin 28) (j : ℕ) := widths.getD ((i.val-7)*5+j) 0
private def integralRate (i : Fin 28) := (component i 0 : ℚ) / component i 1
private def integralUnits (i : Fin 28) (a : Fin 3) := component i (a.val+2)

private def basis (i : Fin 28) (h : ∀ a, RoundedRates.weight i a =
    integralRate i * integralUnits i a) : WidthBasis i where
  units := integralUnits i
  rate := integralRate i
  nn := by unfold integralRate; positivity
  exactRate := h

def width8 : WidthBasis 7 := basis 7 (by intro a; fin_cases a <;> decide +kernel)
def width9 : WidthBasis 8 := basis 8 (by intro a; fin_cases a <;> decide +kernel)
def width10 : WidthBasis 9 := basis 9 (by intro a; fin_cases a <;> decide +kernel)
def width11 : WidthBasis 10 := basis 10 (by intro a; fin_cases a <;> decide +kernel)
def width12 : WidthBasis 11 := basis 11 (by intro a; fin_cases a <;> decide +kernel)
def width13 : WidthBasis 12 := basis 12 (by intro a; fin_cases a <;> decide +kernel)
def width14 : WidthBasis 13 := basis 13 (by intro a; fin_cases a <;> decide +kernel)
def width15 : WidthBasis 14 := basis 14 (by intro a; fin_cases a <;> decide +kernel)
def width16 : WidthBasis 15 := basis 15 (by intro a; fin_cases a <;> decide +kernel)
def width17 : WidthBasis 16 := basis 16 (by intro a; fin_cases a <;> decide +kernel)
def width18 : WidthBasis 17 := basis 17 (by intro a; fin_cases a <;> decide +kernel)
def width19 : WidthBasis 18 := basis 18 (by intro a; fin_cases a <;> decide +kernel)
def width20 : WidthBasis 19 := basis 19 (by intro a; fin_cases a <;> decide +kernel)
def width21 : WidthBasis 20 := basis 20 (by intro a; fin_cases a <;> decide +kernel)
def width22 : WidthBasis 21 := basis 21 (by intro a; fin_cases a <;> decide +kernel)
def width23 : WidthBasis 22 := basis 22 (by intro a; fin_cases a <;> decide +kernel)
def width24 : WidthBasis 23 := basis 23 (by intro a; fin_cases a <;> decide +kernel)
def width25 : WidthBasis 24 := basis 24 (by intro a; fin_cases a <;> decide +kernel)
def width26 : WidthBasis 25 := basis 25 (by intro a; fin_cases a <;> decide +kernel)
def width27 : WidthBasis 26 := basis 26 (by intro a; fin_cases a <;> decide +kernel)
def width28 : WidthBasis 27 := basis 27 (by intro a; fin_cases a <;> decide +kernel)

#print axioms width8
#print axioms width28
