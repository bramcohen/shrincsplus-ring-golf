import Uniform2754LightFittedLoad

/-! UNTESTED. The bill row b = 7 of a fitted load does not read the occupancy bases.
`ticketRatio` takes its first branch at b = 7 and uses only the first-window column `first` and the grid
state selected by `cuts` (through the prefix amounts of `ordinary 6` and `wild 6`). The menus, which are built
from `base` and `last`, are never read. So two loads with the same `cuts` and `first` have identical bill rows
at b = 7, whatever `base` and `last` are, and unit menus are realistic for probes of that row. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 32000

namespace FittedLoad

theorem ratio_seven (F G : FittedLoad) (t : Fin 28) (hc : F.cuts = G.cuts)
    (hf : F.first = G.first) (j : ℕ) :
    (F.inputs t).ratio t 7 j = (G.inputs t).ratio t 7 j := by
  obtain ⟨c, f, l, b⟩ := F
  obtain ⟨c', f', l', b'⟩ := G
  dsimp only at hc hf
  subst hc hf
  unfold FittedLoad.inputs TicketInputs.ratio
  split <;> first | rfl | simp [ticketRatio]

theorem bill_seven (F G : FittedLoad) (t : Fin 28) (hc : F.cuts = G.cuts)
    (hf : F.first = G.first) (j : ℕ) :
    (F.inputs t).bill t 7 j = (G.inputs t).bill t 7 j := by
  simp only [TicketInputs.bill, autoBill, ratio_seven F G t hc hf j]

/-- Replacing the bases leaves the row b = 7 of the bill unchanged. -/
theorem bill_seven_base (F : FittedLoad) (b : Fin 3 → ℕ → Menu) (t : Fin 28) (j : ℕ) :
    ((F.inputs t).bill t 7 j) = (({ F with base := b } : FittedLoad).inputs t).bill t 7 j :=
  bill_seven F { F with base := b } t rfl rfl j

#print axioms ratio_seven
#print axioms bill_seven
#print axioms bill_seven_base
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
