import Uniform2752LightStockRow
import Uniform2754LightPooledTicket

/-! UNTESTED (never built; no toolchain). Port of the 2,753 module `Uniform2754LightStockPrefix` (copied unchanged: it contains no allowance numeral and calls no allowance-bearing theorem; only the imports point at the 2,752 ports). Original note: UNTESTED. Pool the final count and tag before evaluating a continuation. Stage seven uses the first-price table directly. -/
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

open FittedLoad (Arrivals Tags labelView markedPrefixTile markedPrefixTile_eq pooledTicket_eq)
open _root_.Uniform2754.LightCountBill (prefixSum pooledSum)

def stockPrefix (F : FittedLoad) (t : Fin 28) (tags : Tags) (slots extra : Fin 3 → ℕ → ℕ)
    (T : Arrivals) (S : Stock) (b : ℕ) (i : Fin 3) (k x : ℕ) :=
  let A := TicketInputs.ofGrid t F.cuts F.first (fun _ _ _ _ => 0)
  let counts := labelView (A.ordinary i (b-1)) k x
  let wild := A.wild i (b-1) k
  if b = 7 then prefixSum (t.val+1) k x counts wild (labelView F.first k x)
  else
    let p := (F.markedInputs t tags slots extra b).menus i (6-b)
    pooledSum (den (Event.width i) b) (16*radix b) (t.val+1) k x counts wild
      (FitMenu.countView (T i b) k x) (FitMenu.numericPrices (t.val+1) k x p (S i b).markedTable)

theorem stockPrefix_eq (F : FittedLoad) (t : Fin 28) (tags : Tags) (slots extra : Fin 3 → ℕ → ℕ)
    (T : Arrivals) (S : Stock) (b : ℕ) (hb : b ≤ 7) (i : Fin 3) (k x : ℕ)
    (size : k+x ≤ t.val+1) :
    markedPrefixTile t F.cuts F.first b i (T i b)
        (stockWeights F t tags slots extra S i b) k x =
      stockPrefix F t tags slots extra T S b i k x := by
  by_cases last : b = 7
  · simp only [markedPrefixTile_eq, stockPrefix, if_pos last]
  · simp only [stockPrefix, if_neg last]
    exact pooledTicket_eq t F.cuts F.first b (by omega) i (T i b)
      ((F.markedInputs t tags slots extra b).menus i (6-b)) (S i b).markedTable k x size

#print axioms stockPrefix_eq
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
