import Uniform2752ReaderLinks
import Uniform2752ReaderBill

/-! The path estimate can use the proposed rates and target hits
on the replayed snapshots. Their realization uses the same action
balance and the same current tape word as the terminal payment. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Windows RateAudit Counter92
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (emptyCore)
open Uniform2754.Compiler Uniform2754.Compiler.Tape
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB
open Stopped Stopped.Reader Projection _root_.Alias29.TableRun
open _root_.Alias29.Contest (Programs)
open _root_.Alias29.U2754.Digest (Answer)
open ReaderService Channel
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 10000
attribute [local irreducible] frame
open Finset
namespace PhysicalTag
variable {sz : ShrincsGolf.Sizes} {K : Type} {q : ℕ}
    (a : PhysicalTag sz K) (pg : Programs sz) (adv : ShrincsGolf.Adversary sz)
    (g : Game Answer) (u : ReaderAtom q)
    (c : Proposal (enlarged sz) K)

def replayViews : Fin (q-4) → Snapshot (enlarged sz) K :=
  let s := a.tag pg adv q
  Suffix.tailView (s.launches u.2.2 (s.cleanCore g u))

def bids (i : Fin (q-4)) := proposed padding c (a.replayViews pg adv g u i)

theorem actual_bid (hq : 4 ≤ q) (hc : a.cls = fun _ => c)
    (hp : PrefixBudget padding c (a.replayViews pg adv g u)) (i : Fin (q-4)) :
    let s := a.tag pg adv q
    s.tick u.2.2 (s.cleanCore g u) (Suffix.idx i) =
      guarded (a.bids pg adv g u c i) := by
  let s := a.tag pg adv q
  refine (s.tick_suffix (a.calm pg adv) hq _ _ _).trans ?_
  change traceChoices (ReaderService.policy a.x padding a.cls) (q-4)
    (Suffix.tailTape u.2.2) (a.replayViews pg adv g u) () 0 i = _
  rw [hc]
  exact choice_eq padding c _ a.x _ hp i

theorem fee_eq (hq : 4 ≤ q) (hc : a.cls = fun _ => c)
    (hp : PrefixBudget padding c (a.replayViews pg adv g u)) :
    (a.tag pg adv q).rateSum g u = ∑ i, (a.bids pg adv g u c i).rate.fee := by
  refine sum_congr rfl fun i _ => ?_
  exact congrArg (fun z : StepChoice Unit => z.rate.fee) (a.actual_bid pg adv g u c hq hc hp i)

theorem mark_of_target (hq : 4 ≤ q) (hc : a.cls = fun _ => c)
    (hp : PrefixBudget padding c (a.replayViews pg adv g u)) (i : Fin (q-4))
    (count : ((univ.filter (a.bids pg adv g u c i).target).card : ℚ) ≤
      2^256 * physicalCap (a.bids pg adv g u c i).row)
    (hit : (a.bids pg adv g u c i).target (u.2.2 (Suffix.idx i))) :
    (a.tag pg adv q).marked g u := by
  refine Or.inr ⟨i, ?_⟩
  have e := a.actual_bid pg adv g u c hq hc hp i
  dsimp only at e
  rw [e, Bid.guard _ count]
  exact hit

end PhysicalTag
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
