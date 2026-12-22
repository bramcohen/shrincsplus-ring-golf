import Uniform2754LightCachedRow
import Uniform2754LightProbePrefix

/-! UNTESTED. Each row can discard its probe and cache after proving its
bound. No agreement between different row witnesses is required. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

namespace FittedLoad

def ProbeRow (F : FittedLoad) (t : Fin 28) (b : ℕ) (i : Fin 3) (bound : ℕ) : Prop :=
  ∃ (r : Fin 3 → ℕ → Menu) (tags : Tags),
    F.probeMatches r b i = true ∧
    (b ≠ 7 → FitMenu.CacheThrough (Event.width i) (t.val+1) (r i) F.last (tags i) (6-b)) ∧
    ((({ F with base := r } : FittedLoad).cachedInputs t tags).bill t b i.val).2 ≤ bound

theorem ProbeRow.bound {F : FittedLoad} {t : Fin 28} {b : ℕ} {i : Fin 3} {n : ℕ}
    (row : F.ProbeRow t b i n) : ((F.inputs t).bill t b i.val).2 ≤ n := by
  obtain ⟨r, tags, same, checked, le⟩ := row
  rw [bill_eq_of_probe F r t b i same,
    bill_eq_of_cached_prefix ({ F with base := r } : FittedLoad) t tags b i checked]
  exact le

theorem ceiling_of_probe_rows (F : FittedLoad) (t : Fin 28) (rows : ℕ → ℕ → ℕ) (cap : ℕ)
    (checked : ∀ b < 8, ∀ i : Fin 3, F.ProbeRow t b i (rows b i.val))
    (total : ((List.range 24).map fun j => rows (j/3) (j%3)).sum ≤ cap * 10^6) :
    (F.inputs t).ceiling t ≤ cap := by
  refine TicketInputs.ceiling_of_rows (F.inputs t) t rows cap ?_ total
  intro b hb j hj
  exact (checked b hb ⟨j,hj⟩).bound

#print axioms ceiling_of_probe_rows
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
