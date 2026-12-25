import Uniform2754LightSplitPrefix
import Uniform2752LightMixedPrefix

/-! UNTESTED. The final stage reads the fee directly. Earlier stages can share the pooled arrival list across all groups. -/
set_option autoImplicit false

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


open FittedLoad (Arrivals Tags labelView)
open _root_.Uniform2754.LightCountBill (prefixSum)
open _root_.Uniform2754.LightPriceDigits (splitPrefix splitPass_eq)

def splitBounds (F : FittedLoad) (t : Fin 28) (tags : Tags) (slots extra : Fin 3 → ℕ → ℕ)
    (T : Arrivals) (S : Stock) : PrefixBounds := fun b i k x =>
  let A := TicketInputs.ofGrid t F.cuts F.first (fun _ _ _ _ => 0)
  let counts := labelView (A.ordinary i (b-1)) k x
  let wild := A.wild i (b-1) k
  if b = 7 then prefixSum (t.val+1) k x counts wild (labelView F.first k x)
  else
    let p := (F.markedInputs t tags slots extra b).menus i (6-b)
    splitPrefix (den (Event.width i) b) (16*radix b) (t.val+1) k x counts wild
      (FitMenu.countView (T i b) k x) p ((S i b).markedTable k)

theorem splitBounds_eq (F : FittedLoad) (t : Fin 28) (tags : Tags) (slots extra : Fin 3 → ℕ → ℕ)
    (T : Arrivals) (S : Stock) (dense : PrefixMask) :
    evalPrefix F t tags slots extra T S dense = splitBounds F t tags slots extra T S := by
  funext b i k x
  have same : splitBounds F t tags slots extra T S b i k x =
      weightedPrefix F t tags slots extra T S b i k x := by
    simp only [splitBounds, splitPrefix, splitPass_eq, weightedPrefix, FitMenu.pooledLane]
    <;> first | rfl | (split <;> rfl)
  simp only [evalPrefix, same, weightedPrefix_eq, ite_self]

#print axioms splitBounds_eq
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
