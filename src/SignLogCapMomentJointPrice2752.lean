import SignLogCapMomentJointStages2752
import SignLogCapMomentReplayPrice2752

/-! JointLiveWidths2752. -/
namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open SignerLog (image sub)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
open Finset BigOperators
noncomputable section
set_option autoImplicit false
open Classical

set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
namespace FreshCut
variable {D : Finset Query} (sk : SecretKey) {α : Type} (top : OracleComp HashSpec α) (m : Message)
  (tree0 : Message → (D → Option (BitVec 256)) → MachineState)
  (mark0 : Message → (D → Option (BitVec 256)) → Mark)


variable {i : ℕ} {g g' : D → BitVec 256}

open Uniform2754.Calls (Width)
open Uniform2752.SignSheet15 (rate15)

abbrev JointWidth (i : ℕ) (j : Level) (g : D → BitVec 256) (q : D) (w : Width) :=
  JointData sub sk (keyedView tree0 top) (keyedView mark0 top) top m i j
    (view sk top m tree0 mark0 i g) q
    (markC sk top m tree0 mark0 i (kap sk top m tree0 mark0 i g)) (fsC sk top m tree0 mark0 i (kap sk top m tree0 mark0 i g)) w

def liveWidth_of_joint {j : Level} {q : D} {w : Width}
    (hl : (onTables sk tree0 mark0 m).live i g = some j)
    (hq : (q : Query) = scanQuery sub sk i ((m,g) : Sample D))
    (x : JointWidth sk (Top.root Top.scanFull sk) m tree0 mark0 i j g q w) :
    LiveWidth sk (Top.root Top.scanFull sk) m tree0 mark0 i j g q w := by
  apply JointData.toStages x
  intro h e live fresh wide
  let topK := Top.root Top.scanFull sk
  have hl' : liveAt sub sk (keyedView tree0 topK) (keyedView mark0 topK) i
      ((m,g) : Sample D) = some j := hl
  have seed := seedSeen_on_live sk m tree0 mark0 i j g hl'
  have k := (view_iff_kap hl' seed (g' := h)).mp e
  have query := (scanQuery_class k).trans hq.symm
  have rep : scanReply sub sk i ((m,h) : Sample D) = h q := by
    unfold scanReply hashOf
    rw [query, extend, dif_pos q.property]
  rw [cut_hmark i j _ h k live, cut_hfs i j _ h k live, ← rep]
  exact (kindAt_fresh_iff sub sk (keyedView tree0 topK) (keyedView mark0 topK)
    i ((m,h) : Sample D) w).mp ⟨fresh,wide⟩

structure JointEstimates where
  entry : ∀ m i, i < 2^25 → ∀ j h, (onTables sk tree0 mark0 m).live i h = some j →
    EntryGap sk (Top.root Top.scanFull sk) m tree0 mark0 h
  step : ∀ m i, i < 2^25 → ∀ j h, (onTables sk tree0 mark0 m).live i h = some j →
    StepGap sk (Top.root Top.scanFull sk) m tree0 mark0 h
  stages : ∀ m i, i < 2^25 → ∀ j h, (onTables sk tree0 mark0 m).live i h = some j →
    ∀ q : D, (q : Query) = scanQuery sub sk i ((m,h) : Sample D) →
    ∀ w, JointWidth sk (Top.root Top.scanFull sk) m tree0 mark0 i j h q w
  shared : ∀ m i, i < 2^25 → ∀ j, SharedInputs sk m tree0 mark0 i j

def live_of_joint (x : JointEstimates sk tree0 mark0) :
    LiveEstimates sk tree0 mark0 where
  entry := x.entry
  step := x.step
  stages m i hi j h live q hq w :=
    liveWidth_of_joint sk m tree0 mark0 live hq (x.stages m i hi j h live q hq w)
  shared := x.shared

theorem table_laws_of_joint (done : images2752.Termination)
    (covers : ∀ m, footprint (liftM (images2752.run .sign (sk,m)) : OracleComp World _) ⊆ D)
    (x : JointEstimates sk tree0 mark0) (msg : Message) :
    StageLaws sheet15Flow (onTables sk tree0 mark0 msg) :=
  table_laws sk tree0 mark0 done covers
    (table_inputs_of_live sk tree0 mark0 done covers (live_of_joint sk tree0 mark0 x)) msg

theorem sign_price_of_joint (done : images2752.Termination)
    (covers : ∀ m, footprint (liftM (images2752.run .sign (sk,m)) : OracleComp World _) ⊆ D)
    (tree : footprint (liftM (KeygenTie.plan.tree sk) : OracleComp World _) ⊆ D)
    (x : JointEstimates sk (treeF sk) (markF sk)) :
    (𝔼 m, images2752.signPrice sk m) ≤ (2 : ℝ)^16 :=
  sign_price_of_live_estimates sk done covers tree (live_of_joint sk _ _ x)

#print axioms liveWidth_of_joint
#print axioms live_of_joint
#print axioms table_laws_of_joint
#print axioms sign_price_of_joint
end FreshCut
end
end Alias29.U2752.LogCap.Price
