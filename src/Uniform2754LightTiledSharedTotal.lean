import Uniform2754LightArrivalShared

/-! UNTESTED. Switch only the first interior ticket to the partial menu.
The endpoint charges do not use any interior table. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad

def tiledSharedUnits (F : FittedLoad) (t : Fin 28) (tags : Tags)
    (slots extra hits : Fin 3 → ℕ → ℕ) (T : Arrivals) (b : ℕ) (i : Fin 3) :=
  if 1 ≤ b ∧ b ≤ 6 then
    let A := if b = 1 then F.sharedInputs t slots extra else F.cachedInputs t tags
    tiledUnit A t b i (T i b)
  else F.sharedUnits t tags slots extra hits b i

theorem total_le_tiledShared (F : FittedLoad) (t : Fin 28) (tags : Tags)
    (slots extra hits : Fin 3 → ℕ → ℕ) (T : Arrivals)
    (ok : ∀ i, F.ArrivalShared t tags slots extra hits T i) :
    (F.inputs t).total t ≤ ((List.range 24).map fun j =>
      F.tiledSharedUnits t tags slots extra hits T (j/3) ⟨j%3, Nat.mod_lt _ (by decide)⟩).sum := by
  have eq (b : ℕ) (i : Fin 3) : F.tiledSharedUnits t tags slots extra hits T b i =
      F.sharedUnits t tags slots extra hits b i := by
    unfold tiledSharedUnits
    split
    · rename_i h
      have priced (A : TicketInputs) :=
        tiledUnit_eq A t b i (T i b) h.1 h.2 ((ok i).slices b h.1 h.2)
      simp only [priced]
      by_cases one : b = 1
      · subst b
        simp only [sharedUnits, if_pos rfl]
      · simp only [sharedUnits, if_neg one, compactUnits, if_neg (show b ≠ 0 by omega)]
    · rfl
  simp only [eq]
  exact F.total_le_shared t tags slots extra hits (fun i => (ok i).upper)

#print axioms total_le_tiledShared

end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
