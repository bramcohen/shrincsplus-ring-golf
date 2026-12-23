import Uniform2754LightBillCongr

/-! UNTESTED. A row bound proved for an unpacked probe base `r` transfers to the fitted load `F` whenever
`r` and `F.base` agree on the four occupancy columns of the width `i`, for the menu indices up to `6-b`
(`FittedLoad.bill_congr`). Row `b = 7` needs no agreement. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

namespace FittedLoad

theorem bill_le_of_probe (F : FittedLoad) (r : Fin 3 → ℕ → Menu) (t : Fin 28) (b : ℕ) (i : Fin 3)
    (same : b ≠ 7 → ∀ n ≤ 6-b, ∀ g, ∀ j < 4, F.base i n g j = r i n g j) (bound : ℕ)
    (probe : ((({ F with base := r } : FittedLoad).inputs t).bill t b i.val).2 ≤ bound) :
    ((F.inputs t).bill t b i.val).2 ≤ bound := by
  rw [bill_congr F r t b i same]
  exact probe

#print axioms bill_le_of_probe
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
