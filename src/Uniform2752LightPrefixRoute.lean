import Uniform2752LightPrefixChecks
import Uniform2754LightPooledLane

/-! UNTESTED. A dense row can combine splits before pricing. A sparse row can retain the zero-skipping projected price check. -/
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
open _root_.Uniform2754.LightCountBill (prefixSum retainedSum)

def weightedPrefix (F : FittedLoad) (t : Fin 28) (tags : Tags) (slots extra : Fin 3 → ℕ → ℕ)
    (T : Arrivals) (S : Stock) (b : ℕ) (i : Fin 3) (k x : ℕ) :=
  let A := TicketInputs.ofGrid t F.cuts F.first (fun _ _ _ _ => 0)
  let counts := labelView (A.ordinary i (b-1)) k x
  let wild := A.wild i (b-1) k
  if b = 7 then prefixSum (t.val+1) k x counts wild (labelView F.first k x)
  else
    let p := (F.markedInputs t tags slots extra b).menus i (6-b)
    retainedSum (t.val+1) k x (FitMenu.pooledLane (den (Event.width i) b) (16*radix b) (t.val+1) k x counts wild
      (FitMenu.countView (T i b) k x) p (S i b).markedTable)

theorem weightedPrefix_eq (F : FittedLoad) (t : Fin 28) (tags : Tags) (slots extra : Fin 3 → ℕ → ℕ)
    (T : Arrivals) (S : Stock) (b : ℕ) (i : Fin 3) (k x : ℕ) :
    weightedPrefix F t tags slots extra T S b i k x = stockPrefix F t tags slots extra T S b i k x := by
  simp only [weightedPrefix, stockPrefix, FitMenu.pooledLane_eq]

def routedPrefixes (F : FittedLoad) (t : Fin 28) (tags : Tags) (slots extra : Fin 3 → ℕ → ℕ)
    (T : Arrivals) (S : Stock) (v : PrefixBounds) (i : Fin 3) (k x : ℕ) (dense : ℕ → Bool) :=
  (List.range 7).all fun j =>
    let b := j+1
    let cost := if dense b then weightedPrefix F t tags slots extra T S b i k x
      else stockPrefix F t tags slots extra T S b i k x
    decide (cost ≤ v b i k x)

theorem routedPrefixes_eq (F : FittedLoad) (t : Fin 28) (tags : Tags) (slots extra : Fin 3 → ℕ → ℕ)
    (T : Arrivals) (S : Stock) (v : PrefixBounds) (i : Fin 3) (k x : ℕ) (dense : ℕ → Bool) :
    routedPrefixes F t tags slots extra T S v i k x dense =
      prefixChecks F t tags slots extra T S v i k x := by
  simp only [routedPrefixes, prefixChecks, weightedPrefix_eq, ite_self]

#print axioms routedPrefixes_eq
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
