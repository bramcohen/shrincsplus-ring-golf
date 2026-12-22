import Uniform2754LightMenuChain
import Uniform2754LightGrossFits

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
open Forward
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open Paired.Duty.Numeric Reuse Reuse.Later
open LeanBridge (binding)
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

#print axioms valid_inputs
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
