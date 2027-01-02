import SignLogCapMomentSharedCyl2752
import SignLogCapMomentBuilderQueryCut2752
import SignLogCapMomentPaidTimedPrefix2752
import SignLogCapMomentOriginalFrozen2752
import SignLogCapMomentFreshInstalled2752
import SignLogCapMomentScanBoundary2752

/-! Fixed physical entry and finite domain of a timed continuation.
See docs/reduction/SharedCylinderNativeReplay2752.md. -/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open SignerLog (image sub)
open Signer.Scan.Attached (Layer)
open SignerLog.Scan.TargetStages.Retry.A5 (Builder)
open Uniform2752.Digest (Mark)
open Uniform2752.Asked (calls)
open Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 4200000

/-- Every sample in a reached stage cylinder has the same native clock and entry execution. -/
theorem shared_cylinder_fixed_execution {D : Finset Query} {α : Type} (sk : SecretKey)
    (top : OracleComp HashSpec α) (m : Message) (i : ℕ)
    (tree0 : Message → (D → Option (BitVec 256)) → MachineState)
    (mark0 : Message → (D → Option (BitVec 256)) → Mark) (j : Level) (s : Fin 3) (c : K D) (n : ℕ)
    {z g : D → BitVec 256} (entry : sharedEntry sk top m i tree0 mark0 j s c z) :
    let r0 := sharedEntry sk top m i tree0 mark0 j s c
    let run := runC sk top m i r0
    let e0 := e0C sk top m i tree0 mark0 s
    let Next := sharedNext sk m i tree0 mark0 j s
    let stop := StopC sk m i tree0 mark0 j Next
    let e := Chain.stageEnd run e0 stop
    (∀ k < n, PassC sk m i tree0 mark0 j Next k (e (k+1) z) (run z (e (k+1) z))) →
    Cyl (sharedStageCoords sk top m i (e n z) z) (fun q => z q.val) g →
      e n z = e n g ∧ run z (e n z) = run g (e n g) := by
  intro r0 run e0 Next stop e past held
  obtain ⟨_,_,same⟩ := (shared_stage_cylinder sk top m i tree0 mark0 j s c n entry past).mpr held
  exact ⟨Chain.stageObs_times same le_rfl,
    Chain.stageObs_atEnd (hdetC sk top m i r0) same (fun _ result => result) le_rfl⟩

/-- The fixed builder run reproduces its entire global endpoint on the refined cylinder. -/
theorem builder_global_replay_on_cylinder {D : Finset Query} (sk : SecretKey) (m : Message)
    {z g : D → BitVec 256} {S : Finset D} {a : ℕ} {l : Layer} {t : MachineState} {pre : List Query}
    (done : images2752.Termination) (opened : runOpen sub sk (m,z) a)
    (sameEntry : runAt sub sk (m,z) a = runAt sub sk (m,g) a)
    (build : Builder (hashOf ((m,z) : Sample D)) l (runState sub sk (m,z) a) t pre)
    (held : Cyl (S ∪ builderReadSet m (builderQueryCut l (runState sub sk (m,z) a)) z)
      (fun q => z q.val) g) :
    ∃ k, a+k < CYCLE_LIMIT ∧ runAt sub sk (m,g) (a+k) = runAt sub sk (m,z) (a+k) ∧
      runOpen sub sk (m,g) (a+k) ∧ runState sub sk (m,g) (a+k) = t ∧
      runBlocks sub sk (m,g) (a+k) - runBlocks sub sk (m,g) a =
        runBlocks sub sk (m,z) (a+k) - runBlocks sub sk (m,z) a := by
  obtain ⟨k,_,localEq,localOpen,localState⟩ := builder_return_on_cylinder m build held
  have otherOpen : runOpen sub sk (m,g) a := by unfold runOpen; rw [← sameEntry]; exact opened
  have state : runState sub sk (m,g) a = runState sub sk (m,z) a := congrArg Execution.state sameEntry.symm
  let initial := runState sub sk (m,z) a
  have eqG : runAt sub sk (m,g) (a+k) =
      (evalWithAnswerFn (hashOf ((m,g) : Sample D)) (execute image k initial)).charge
        (runAt sub sk (m,g) a).cycles (runAt sub sk (m,g) a).compressions := by
    have split : runAt sub sk (m,g) (a+k) =
        (evalWithAnswerFn (hashOf ((m,g) : Sample D)) (execute image k (runState sub sk (m,g) a))).charge
          (runAt sub sk (m,g) a).cycles (runAt sub sk (m,g) a).compressions := by
      unfold runAt
      rw [evaluated_execute_split]
      exact if_pos otherOpen
    rw [split,state]
  have eqZ : runAt sub sk (m,z) (a+k) =
      (evalWithAnswerFn (hashOf ((m,z) : Sample D)) (execute image k initial)).charge
        (runAt sub sk (m,z) a).cycles (runAt sub sk (m,z) a).compressions := by
    unfold runAt
    rw [evaluated_execute_split]
    exact if_pos opened
  have endpoint : runAt sub sk (m,g) (a+k) = runAt sub sk (m,z) (a+k) := by
    rw [eqG,eqZ,localEq,sameEntry]
  have openEnd : runOpen sub sk (m,g) (a+k) := by
    unfold runOpen
    rw [eqG,Execution.charge_exit]
    exact localOpen
  have small : a+k < CYCLE_LIMIT := Nat.lt_of_not_ge (fun late =>
    FreshCut.closed_at_limit sk done m g (runOpen_down sk late openEnd))
  refine ⟨k,small,endpoint,openEnd,?_,?_⟩
  · unfold runState
    rw [eqG,Execution.charge_state]
    exact localState
  · unfold runBlocks
    rw [endpoint,sameEntry]

/-- The actual signer footprint covers any open timed native excursion. -/
theorem native_timed_queries_in_domain {D : Finset Query} (sk : SecretKey) (m : Message) (g : D → BitVec 256)
    (done : images2752.Termination) (cover : FreshCut.Covered (D := D) sk m)
    {a : ℕ} {t : MachineState} {qs : List Query} (opened : runOpen sub sk (m,g) a)
    (tape : TimedCalls (hashOf ((m,g) : Sample D)) image (runState sub sk (m,g) a) t qs) :
    ∀ q ∈ qs, q ∈ D := by
  obtain ⟨k,live,_,reads⟩ := timed_calls_after sk (m,g) opened tape
  have fits : a+k < CYCLE_LIMIT := Nat.lt_of_not_ge (fun late =>
    FreshCut.closed_at_limit sk done m g (runOpen_down sk late live))
  intro q member
  have native : q ∈ calls (hashOf ((m,g) : Sample D)) (execute image k (runState sub sk (m,g) a)) := by
    rw [reads]
    exact member
  have global : q ∈ readBefore sub sk m (a+k) g :=
    calls_execute_continue image (hashOf ((m,g) : Sample D)) a (entryOf sub sk (m,g)) k q opened native
  exact cover g q (readBefore_subset_of_le sub sk m fits.le g q global)

#print axioms shared_cylinder_fixed_execution
#print axioms builder_global_replay_on_cylinder
#print axioms native_timed_queries_in_domain

end
end Alias29.U2752.LogCap.Price
