import Uniform2752LightThreeCap
import Uniform2752LightTileCap

/-! UNTESTED. A load is billed at one more than its table index. The first active index uses the separate three-load menu. -/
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


structure TileData where
  cuts : Thresholds
  first : Window → ℕ
  last : Bool → Window → ℕ
  tags : FittedLoad.Tags
  slots : Fin 3 → ℕ → ℕ
  extra : Fin 3 → ℕ → ℕ
  hits : Fin 3 → ℕ → ℕ
  bounds : PrefixBounds

def TileData.load (D : TileData) (t : Fin 28) (base : Fin 3 → ℕ → Menu) :=
  pricedLoad t D.cuts base D.first D.last

def tileBudget (p tags : Fin 3 → ℕ → Menu) (hits : Fin 3 → ℕ → ℕ)
    (base : Fin 28 → Fin 3 → ℕ → Menu) (data : Fin 28 → TileData) (q : ℕ) : ℕ :=
  if q = 3 then FittedLoad.storedCap p tags hits
  else if h : 4 ≤ q ∧ q ≤ 28 then
    let t : Fin 28 := ⟨q-1, by omega⟩
    let D := data t
    tileCap (D.load t (base t)) t D.hits D.bounds
  else 0

theorem tileBudget_later (p tags : Fin 3 → ℕ → Menu) (hits : Fin 3 → ℕ → ℕ)
    (base : Fin 28 → Fin 3 → ℕ → Menu) (data : Fin 28 → TileData)
    (t : Fin 28) (lo : 3 ≤ t.val) :
    tileBudget p tags hits base data (t.val+1) =
      tileCap ((data t).load t (base t)) t (data t).hits (data t).bounds := by
  rw [tileBudget, if_neg (show t.val+1 ≠ 3 by omega),
    dif_pos (show 4 ≤ t.val+1 ∧ t.val+1 ≤ 28 by omega)]
  have e : (⟨t.val + 1 - 1, by omega⟩ : Fin 28) = t := Fin.ext (Nat.add_sub_cancel t.val 1)
  simp only [e]

#print axioms tileBudget_later
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
