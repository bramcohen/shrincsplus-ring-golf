import Uniform2754LightBudgetBlock
import Uniform2754LightMarkedInvoice

/-! UNTESTED. The owner may choose the depth, menu bases and mirror
per load. Only the singleton block is needed by the parent proof. -/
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

theorem block_of_marked (t : Fin 28) (lo : 3 ≤ t.val) (cuts : Thresholds)
    (flight : 19 ≤ t.val → Reuse.Check grid cuts t)
    (d : ℕ) (base : Fin 3 → ℕ → Menu) (M : BankLoad)
    (mirror : packed t d base = M) (cap : ℕ)
    (tags : FittedLoad.Tags) (slots extra hits : Fin 3 → ℕ → ℕ)
    (T W : FittedLoad.Arrivals)
    (checked :
      let A := { M with cuts := if t.val ≤ 18 then settingsAt t else cuts }
      let F := A.load t
      (∀ i, F.ArrivalShared t tags slots extra hits T i) ∧
      (∀ i b, 1 ≤ b → b ≤ 6 →
        FitMenu.MarkedWeights (Event.width i) b (t.val+1)
          ((F.markedInputs t tags slots extra b).menus i (6-b)) (W i b)) ∧
      ((List.range 24).map fun j =>
        F.markedUnits t tags slots extra hits T W (j/3) ⟨j%3, Nat.mod_lt _ (by decide)⟩).sum ≤
          cap * 10^6) :
    BudgetBlock t.val (t.val+1) cap := by
  let A := { M with cuts := if t.val ≤ 18 then settingsAt t else cuts }
  have valid : (A.load t).Unpacked t := by
    have h := packedAt_valid cuts d base t flight
    unfold packedAt at h
    rw [mirror] at h
    exact h
  obtain ⟨invoice, weights, total⟩ := checked
  have bound := (A.load t).total_le_marked t tags slots extra hits T W invoice weights
  exact (localBudget_of_total (t := t) (cap := cap) (by omega) valid (bound.trans total)).block

#print axioms block_of_marked
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
