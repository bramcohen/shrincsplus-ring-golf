import SignLogCapMomentSharedCyl2752

/-! A reached shared observation fixes its scheduled machine state.
See docs/reduction/SharedReachedOwnerStage2752.md. -/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf OracleComp RiscvZkvm.Rv64 Alias29.Contest
open SignerLog (sub)
open Uniform2752.Digest (Mark)
open Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

theorem shared_stage_run_eq_of_observation {D : Finset Query} (sk : SecretKey)
    {α : Type} (top : OracleComp HashSpec α) (m : Message) (i : ℕ)
    (r0 : (D → BitVec 256) → Prop)
    (tree0 : Message → (D → Option (BitVec 256)) → MachineState)
    (mark0 : Message → (D → Option (BitVec 256)) → Mark)
    (j : Level) (s : Fin 3) (n : ℕ) {g g' : D → BitVec 256} :
    let run := runC sk top m i r0
    let e0 := e0C sk top m i tree0 mark0 s
    let Next := sharedNext sk m i tree0 mark0 j s
    let stop := StopC sk m i tree0 mark0 j Next
    let e := Chain.stageEnd run e0 stop
    let observe := Chain.stageObs run (obsC sk top m i r0) e0 stop
    observe n g = observe n g' →
      e n g = e n g' ∧
        runAt sub sk ((m, g) : Sample D) (e n g) =
          runAt sub sk ((m, g') : Sample D) (e n g') := by
  intro run e0 Next stop e observe same
  have time := Chain.stageObs_times same (k := n) le_rfl
  have view := congrArg Prod.snd same
  change obsC sk top m i r0 (e n g) g = obsC sk top m i r0 (e n g') g' at view
  rw [← time] at view
  have reveal : obsAt sub sk m (e n g) g = obsAt sub sk m (e n g) g' :=
    congrArg Prod.fst view
  have equalRun : runAt sub sk ((m, g) : Sample D) (e n g) =
      runAt sub sk ((m, g') : Sample D) (e n g) :=
    runAt_det sub sk m reveal le_rfl
  exact ⟨time, by simpa only [← time] using equalRun⟩

#print axioms shared_stage_run_eq_of_observation
end
end Alias29.U2752.LogCap.Price
