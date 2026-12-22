import Uniform2754LightMarkedAmount
import Uniform2754LightTiledSharedTotal

/-! UNTESTED. The same six arrival tables pay for continuation checks
and ticket amounts. Only the latter use binary inherited tags. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad

def markedInputs (F : FittedLoad) (t : Fin 28) (tags : Tags)
    (slots extra : Fin 3 → ℕ → ℕ) (b : ℕ) :=
  if b = 1 then F.sharedInputs t slots extra else F.cachedInputs t tags

def markedUnits (F : FittedLoad) (t : Fin 28) (tags : Tags)
    (slots extra hits : Fin 3 → ℕ → ℕ) (T W : Arrivals) (b : ℕ) (i : Fin 3) :=
  if 1 ≤ b ∧ b ≤ 6 then
    pairedUnit (F.markedInputs t tags slots extra b) t b i (T i b) (W i b)
  else F.sharedUnits t tags slots extra hits b i

theorem total_le_marked (F : FittedLoad) (t : Fin 28) (tags : Tags)
    (slots extra hits : Fin 3 → ℕ → ℕ) (T W : Arrivals)
    (ok : ∀ i, F.ArrivalShared t tags slots extra hits T i)
    (weights : ∀ i b, 1 ≤ b → b ≤ 6 →
      FitMenu.MarkedWeights (Event.width i) b (t.val+1)
        ((F.markedInputs t tags slots extra b).menus i (6-b)) (W i b)) :
    (F.inputs t).total t ≤ ((List.range 24).map fun j =>
      F.markedUnits t tags slots extra hits T W (j/3) ⟨j%3, Nat.mod_lt _ (by decide)⟩).sum := by
  have eq (b : ℕ) (i : Fin 3) : F.markedUnits t tags slots extra hits T W b i =
      F.tiledSharedUnits t tags slots extra hits T b i := by
    unfold markedUnits tiledSharedUnits
    by_cases h : 1 ≤ b ∧ b ≤ 6
    · rw [if_pos h, if_pos h]
      let A := F.markedInputs t tags slots extra b
      change pairedUnit A t b i (T i b) (W i b) = tiledUnit A t b i (T i b)
      have amount := (weights i b h.1 h.2).amount ((ok i).slices b h.1 h.2)
      simp only [pairedUnit, tiledUnit, A, amount]
    · rw [if_neg h, if_neg h]
  simp only [eq]
  exact F.total_le_tiledShared t tags slots extra hits T ok

#print axioms total_le_marked
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
