import Uniform2752LightPrefixChecks

/-! UNTESTED (never built; no toolchain). Port of the 2,753 module `Uniform2754LightTileUnits` (copied unchanged: it contains no allowance numeral and calls no allowance-bearing theorem; only the imports point at the 2,752 ports). Original note: UNTESTED. Once prefix bounds are fixed, derive all 24 row allocations by exact ceiling division. Only the final load total needs a separate allowance. -/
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

open _root_.Uniform2754.LightRecordCeiling
open FittedLoad (rootSparseQ markedRootCheck markedPrefixTotal)

def tileRatio (F : FittedLoad) (t : Fin 28) (hits : Fin 3 → ℕ → ℕ)
    (v : PrefixBounds) (b : ℕ) (i : Fin 3) : ℕ × ℕ :=
  let u := Event.width i
  let q := t.val+1
  if b = 0 then
    (rootSparseQ u q (rootMenu (F.base i 6) (hits i)), u^q * advanceUnit u 0 q (H q))
  else
    (tileTotal q (v b i), if b = 7 then 2^(192+144) else 2^192 * advanceUnit u b q (H q))

def tileUnits (F : FittedLoad) (t : Fin 28) (hits : Fin 3 → ℕ → ℕ)
    (v : PrefixBounds) (b : ℕ) (i : Fin 3) :=
  leastUnit (tileRatio F t hits v b i) (billWeight t i.val) (stagePair b)

theorem priceTotals_auto (F : FittedLoad) (t : Fin 28) (hits : Fin 3 → ℕ → ℕ)
    (v : PrefixBounds) (i : Fin 3) : priceTotals F t hits v (tileUnits F t hits v) i = true := by
  have weight : 0 < (billWeight t i.val).2 := by
    rw [billWeight, dif_pos i.isLt]
    exact (Load.commonPrice i t * Load.unitCap i * 10^6).den_pos
  have paid (b : ℕ) (hb : b < 8) :
      rowOk (tileRatio F t hits v b i) (billWeight t i.val) (stagePair b)
        (tileUnits F t hits v b i) = true := by
    refine rowOk_leastUnit (tileRatio F t hits v b i) (billWeight t i.val) (stagePair b) ?_ weight (stagePair_den_pos b)
    have hd := ticketRatio_pos i (t.val+1) F.first (F.base i)
      ((F.inputs t).ordinary i) ((F.inputs t).wild i) b hb
    by_cases root : b = 0
    · subst b
      exact hd
    · by_cases last : b = 7
      · subst b
        exact hd
      · simpa only [tileRatio, ticketRatio, if_neg root, if_neg last] using hd
  rw [priceTotals, Bool.and_eq_true]
  refine ⟨paid 0 (by decide), List.all_eq_true.mpr ?_⟩
  intro j hj
  have lt := List.mem_range.mp hj
  simpa only [tileRatio, if_neg (Nat.succ_ne_zero j), markedPrefixTotal] using paid (j+1) (by omega)

#print axioms priceTotals_auto
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
