import Uniform2752LightPrefixRoute

/-! UNTESTED. Only saved upper bounds require comparisons. Compute other entries exactly with the selected lane or sparse evaluator. -/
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


open FittedLoad (Arrivals Tags)

abbrev PrefixMask := ℕ → Fin 3 → ℕ → ℕ → Bool

def evalPrefix (F : FittedLoad) (t : Fin 28) (tags : Tags) (slots extra : Fin 3 → ℕ → ℕ)
    (T : Arrivals) (S : Stock) (dense : PrefixMask) : PrefixBounds :=
  fun b i k x => if dense b i k x then weightedPrefix F t tags slots extra T S b i k x
    else stockPrefix F t tags slots extra T S b i k x

def mixedPrefix (keep : PrefixMask) (saved actual : PrefixBounds) : PrefixBounds :=
  fun b i k x => if keep b i k x then saved b i k x else actual b i k x

def prefixTest (keep : PrefixMask) (saved actual : PrefixBounds) (i : Fin 3) (k x : ℕ) :=
  (List.range 7).all fun j =>
    if keep (j+1) i k x then decide (actual (j+1) i k x ≤ saved (j+1) i k x) else true

theorem prefixTest_iff (F : FittedLoad) (t : Fin 28) (tags : Tags) (slots extra : Fin 3 → ℕ → ℕ)
    (T : Arrivals) (S : Stock) (dense keep : PrefixMask) (saved : PrefixBounds) (i : Fin 3) (k x : ℕ) :
    let actual := evalPrefix F t tags slots extra T S dense
    prefixTest keep saved actual i k x = true ↔
      routedPrefixes F t tags slots extra T S (mixedPrefix keep saved actual) i k x
        (fun b => dense b i k x) = true := by
  simp only [prefixTest, routedPrefixes, List.all_eq_true, mixedPrefix, evalPrefix]
  apply forall_congr'
  intro j
  by_cases h : keep (j+1) i k x = true <;> simp [h] <;>
    exact imp_congr_right (fun _ => decide_eq_true_iff)

#print axioms prefixTest_iff
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
