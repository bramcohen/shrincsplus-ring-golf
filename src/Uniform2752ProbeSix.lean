import Uniform2752LightPackedUnits
import Uniform2752LightTileData

/-! Probe for the kernel memory failure of Uniform2752LightSixBudget: each theorem isolates one step. Not meant to land. -/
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


open _root_.Uniform2754.LightRowPlan (Rows)

def packedRowsP (P : RootPack) (F : FittedLoad) (t : Fin 28) (hits : Fin 3 → ℕ → ℕ)
    (a : _root_.Uniform2754.LightRowPlan.Rows) : _root_.Uniform2754.LightRowPlan.Rows :=
  fun b i => if b = 0 then packedUnits P t i (F.base i 6) (hits i) else a b i

theorem probeA (P : RootPack) (F : FittedLoad) (t : Fin 28) (z : Fin 3 → ℕ → ℕ) (v : PrefixBounds) :
    packedRowsP P F t z (tileUnits F t z v) = tileUnits F t z v := by
  sorry

theorem probeB {P : RootPack} (ok : P.Valid) (F : FittedLoad) (t : Fin 28) (z : Fin 3 → ℕ → ℕ)
    (v : PrefixBounds) (i : Fin 3) :
    packedRowsP P F t z (tileUnits F t z v) 0 i = tileUnits F t z v 0 i := by
  show packedUnits P t i (F.base i 6) (z i) = tileUnits F t z v 0 i
  exact packedUnits_eq ok F t z v i

theorem probeC (P : RootPack) (F : FittedLoad) (t : Fin 28) (z : Fin 3 → ℕ → ℕ)
    (v : PrefixBounds) (b : ℕ) (i : Fin 3) (h : ¬ b = 0) :
    packedRowsP P F t z (tileUnits F t z v) b i = tileUnits F t z v b i := by
  show (if b = 0 then packedUnits P t i (F.base i 6) (z i) else tileUnits F t z v b i) = _
  rw [if_neg h]

end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
