import SignRestrictedSame2752
import SignStageImage2752

/-! Transfer the original paid-entry tasks on selected live tables.
See docs/reduction/SignTargetStages2752.md. -/
namespace Alias29.U2752.Signer.Scan.TargetStages.Restriction
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
open Uniform2752.SignRows (AddressStages Stages)
open Uniform2754.Calls.Digest (Stage)
open VisitData (StageTasks inv)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
attribute [local irreducible] SaltWire.index SaltWire.hide message

variable {h : Hash} {p : Place} {v z : MachineState} {sa : Salt} {a : BitVec 256}
  {m : Message} {T : Tariff} {mark : Mark}

theorem stops_of_outcome {U : Stages ℕ Unit} {f : Stage}
    (e : U.outcome h p = Sum.inl f) : AddressStages.Stops U h p f := by
  unfold Stages.outcome at e
  by_cases a3 : (U.r3 h p).2.1 = true
  · rw [if_pos a3] at e
    by_cases a2 : (U.r2 h p).2.1 = true
    · rw [if_pos a2] at e
      by_cases a1 : (U.r1 h p).2.1 = true
      · rw [if_pos a1] at e
        cases a0 : (U.r0 h p).2 with
        | none =>
          rw [a0] at e
          cases e
          exact ⟨a3,a2,a1,a0⟩
        | some x => rw [a0] at e; cases e
      · rw [if_neg a1] at e
        cases e
        exact ⟨a3,a2,Bool.eq_false_iff.mpr a1⟩
    · rw [if_neg a2] at e
      cases e
      exact ⟨a3,Bool.eq_false_iff.mpr a2⟩
  · rw [if_neg a3] at e
    cases e
    exact Bool.eq_false_iff.mpr a3

variable (F : Restriction)

theorem sameOutcome (ok : Reached h (S v sa a) p) :
    (F.stages v sa a).outcome h p = (S v sa a).outcome h p := by
  rw [← Stages.compose_eval, ← Stages.compose_eval]
  exact (F.sameAttempt ok).1

def LiveRange (v z : MachineState) (h : Hash) (mark : Mark) : Prop :=
  ∀ n b st old, Live z h mark (inv z h mark) (n+1) (b+1) st old →
    let a := h (SaltWire.index z h (2^25 - (n+1)))
    let tape := AddressStages.tape z (SaltWire.hide z h) n st a
    ∀ p, Digest.select mark st.1 a = some p →
      Reached tape ((program v).current z tape n a) p

theorem transfer (loaded : Loop.Loaded z m) (range : LiveRange v z h mark)
    (work : StageTasks (program v) T z h mark m) :
    StageTasks (F.model v) T z h mark m := by
  unfold StageTasks
  intro model n b st old live i a tape limit post p sel
  have ok : Reached tape (S v (Loop.nonce (Loop.baseOf z tape) (2^25) n) a) p :=
    range n b st old live p sel
  have eq : ((F.model v).current z tape n a).outcome tape p =
      ((program v).current z tape n a).outcome tape p := F.sameOutcome ok
  have hn : n < 2^25 := live.fuel.2
  have ev : model.visit n b st a =
      (bridge2 T mark (program v).visit m z (SaltWire.hide z h)).visit n b st a := by
    unfold model
    rw [(F.model v).selected loaded _ _ hn b sel, (program v).selected loaded _ _ hn b sel]
    exact congrArg (fun (r : Stage ⊕ Unit) => match r with
      | Sum.inl f => .retry ((p,f)::st.1,Function.update st.2 (Refresh.pos (2^25) n) a)
      | Sum.inr _ => .issue) eq
  obtain ⟨seek,price,run⟩ := work n b st old live p sel
  refine ⟨seek,price,?_⟩
  intro s tree pay data
  obtain ⟨search,exit,finish⟩ := run s tree pay data
  refine ⟨search,?_,?_⟩
  · intro t j hj path
    obtain ⟨miss,room⟩ := exit t j hj path
    refine ⟨?_,room⟩
    intro l retry
    apply stops_of_outcome
    rw [eq]
    exact AddressStages.stop_outcome (miss l retry)
  · unfold post
    rw [ev]
    exact finish

end
end Alias29.U2752.Signer.Scan.TargetStages.Restriction
