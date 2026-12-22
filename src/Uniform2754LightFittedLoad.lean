import Uniform2754LightMenuChain
import Uniform2754LightGrossFits
import Uniform2754LightBatchedRetained

/-! UNTESTED. The fitted invoice uses four positive occupancy bases
per group. All tag fields, transitions and ticket bills are determined.
The last comparison uses the combined warm and terminal allowance. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)
open PhysicalSum.ChainRim.Temperature (Current)
open Forward
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open Paired.Duty.Numeric Reuse Reuse.Later
open LeanBridge (binding)
open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical (batchedTargets)
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 32000

structure FittedLoad where
  cuts : Thresholds
  first : Window → ℕ
  last : Bool → Window → ℕ
  base : Fin 3 → ℕ → Menu

namespace FittedLoad

def inputs (A : FittedLoad) (t : Fin 28) :=
  TicketInputs.ofGrid t A.cuts A.first
    (fun i => FitMenu.chain (Event.width i) (t.val+1) (A.base i) A.last)

structure Valid (A : FittedLoad) (t : Fin 28) : Prop where
  first : FirstSource (t.val+1) A.first
  terminal : TerminalSource (t.val+1) A.last
  bases : ∀ i, ∀ j ≤ 6, FitMenu.Positive (A.base i j)
  saved : t.val ≤ 18 → A.cuts = settingsAt t
  flight : 19 ≤ t.val → Reuse.Check grid A.cuts t
  gross : 19 ≤ t.val → ∀ (i : Fin 3) (j : Fin 6), ∀ k ≤ t.val+1,
    let z := binding grid (Event.width i) (t.val+1) (A.cuts i t).1 (A.cuts i t).2
    WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible (z.state j.val)) (t.val+1) k
      + z.old j.val k < 2^192

theorem valid_inputs {A : FittedLoad} {t : Fin 28} (ok : A.Valid t) :
    (A.inputs t).Valid t A.cuts A.last := by
  refine TicketInputs.valid_ofGrid_gross t A.cuts A.first
    (fun i => FitMenu.chain (Event.width i) (t.val+1) (A.base i) A.last)
    A.last ok.first ok.terminal ?_ ?_ ok.saved ok.flight ok.gross
  · intro i
    exact FitMenu.terminal _ _ _ _ (ok.bases i 0 (by decide))
  · intro i m hm
    exact FitMenu.step i _ _ _ m hm (ok.bases i (m+1) hm)

theorem retained (now : Current) {K : GridInvoice.WidthPolicy} {Y : GridInvoice.Values}
    (good : GridInvoice.Accepted grid K Y) (A : Fin 28 → FittedLoad)
    (ok : ∀ t : Fin 28, 2 ≤ t.val → (A t).Valid t)
    (room : GridInvoice.charge grid K Y +
      (TicketInputs.pooled (fun t => (A t).inputs t) : ℚ) / 10^9 ≤
      batchedTargets.warm + batchedTargets.terminal) :
    (∑ i : Fin 26, retainedAt i) ≤ batchedTargets.warm + batchedTargets.terminal + 123/1000 :=
  TicketInputs.batched_retained now good (fun t => (A t).inputs t)
    (fun t lo => ⟨(A t).cuts, (A t).last, valid_inputs (ok t lo)⟩) room

#print axioms valid_inputs
#print axioms retained
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
