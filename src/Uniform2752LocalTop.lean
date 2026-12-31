import Uniform2752LocalRows

/-! The two top degrees of row 45 (Uniform2754WorkerThreeLowerDescent.md §5.3) on the deep rule.

* `kind_seed`: on an in-domain site the location `(45, i, 35)` is the seed.
* `top33`, `top34`: the calls at output degrees 33 and 34 of row 45 are unaries whose required
  input is the next degree (34, then the seed location 35).  So `local_step` with
  `avail_next` recovers the degree-34 operand from a genuine degree-33 output, and the seed
  reply's location from a genuine degree-34 output.  The two projections (C₁₃₁ at 33, C₁₃₅ at
  34) enter only through which `ProjEq` is the genuine-output test.
-/

set_option autoImplicit false
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Alias29.U2752.Coupled (Adaptive destFull dest_fresh dest_same Cells exchange sum_transfer)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeter (ActionRate actionTable2752 actionTable2752_valid)
open ShrincsGolf ShrincsGolfCandidate.S2795.Wire
open Uniform2754.Menu (Answer Label)
open Uniform2754.Menu.Transport (original)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option exponentiation.threshold 550
open Channel
open Short2755.Primary.RootGame.Alias29.External.Projection (frame frame_eq msg words)
open _root_.Alias29.TableRun
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External.Stopped.Reader
open Short2755 Short2755.Primary
open Windows RateAudit Counter92 Finset
open OracleComp OracleComp.EvalDist
open scoped ENNReal
open Channel.Live

open _root_.Alias29.Contest
open Alias29.U2752.PlayerPath (hits hitPairs pair_count)



variable {sz : Sizes} {K : Type} (Δ : Deep sz K)

theorem cap45 (j : Bottom.Row) (h : j.val = 45) : (Bottom.cap j).val = 35 := by
  unfold Bottom.cap; simp [h]

theorem kind_seed (l : Loc) (so : Δ.siteOK l.2.1 l.2.2.1) (hj : l.2.1.val = 45)
    (he : l.2.2.2.val = 35) : kind Δ l = .seed := by
  unfold kind
  rw [if_neg (not_not.mpr so), if_pos ⟨hj, he⟩]

theorem top34 (l : Loc) (so : Δ.siteOK l.2.1 l.2.2.1) (hj : l.2.1.val = 45)
    (he : l.2.2.2.val = 34) :
    ∃ h, kind Δ l = .unary (next l h) ∧ (next l h).2.2.2.val = 35 ∧ kind Δ (next l h) = .seed := by
  have h : l.2.2.2.val < (Bottom.cap l.2.1).val := by rw [cap45 _ hj]; omega
  refine ⟨h, kind_unary Δ l so h, by show l.2.2.2.val + 1 = 35; omega, ?_⟩
  exact kind_seed Δ (next l h) so hj (by show l.2.2.2.val + 1 = 35; omega)

theorem top33 (l : Loc) (so : Δ.siteOK l.2.1 l.2.2.1) (hj : l.2.1.val = 45)
    (he : l.2.2.2.val = 33) :
    ∃ h, kind Δ l = .unary (next l h) ∧ (next l h).2.2.2.val = 34 := by
  have h : l.2.2.2.val < (Bottom.cap l.2.1).val := by rw [cap45 _ hj]; omega
  exact ⟨h, kind_unary Δ l so h, by show l.2.2.2.val + 1 = 34; omega⟩

#print axioms top34
#print axioms top33
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
