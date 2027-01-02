import SignLogCapMomentPrefix2752
import SignLogCapMomentChain2752

/-! # Hash congruence of the stage stops (CERT.3.2.7)

See docs/reduction/SignLogCapMomentObs2752.md, section "Hash context". The stop predicates of the
fresh tail read the hash only at the seed `SaltWire.seed z` and at the scan index
`SaltWire.index z h i`, and the index reads the hash only at the seed. So two hashes that agree
at both give the same stops.

* `index_congr`, `ready_congr` (with `scanAt_congr` of TraceData), `cut_congr`, `stageEnd_congr`, `stop_congr`.
-/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
noncomputable section
set_option autoImplicit false

variable {z tree : MachineState} {h h' : Hash} {mark : Mark}

theorem index_congr (e : @Eq (BitVec 256) (h (SaltWire.seed z)) (h' (SaltWire.seed z))) (i : ℕ) :
    SaltWire.index z h i = SaltWire.index z h' i := by
  unfold SaltWire.index
  rw [e]

theorem ready_congr (e : @Eq (BitVec 256) (h (SaltWire.seed z)) (h' (SaltWire.seed z))) {i j : ℕ} {s : MachineState} :
    LogCap.Ready z tree h mark i j s ↔ LogCap.Ready z tree h' mark i j s :=
  ⟨fun ⟨fs, d⟩ => ⟨fs, scanAt_congr e d⟩, fun ⟨fs, d⟩ => ⟨fs, scanAt_congr e.symm d⟩⟩

theorem cut_congr (e : @Eq (BitVec 256) (h (SaltWire.seed z)) (h' (SaltWire.seed z))) {i j : ℕ} {s : MachineState} :
    LogCap.Cut (LogCap.Ready z tree h mark) i j s ↔ LogCap.Cut (LogCap.Ready z tree h' mark) i j s := by
  unfold LogCap.Cut
  exact ⟨fun c => c.imp (ready_congr e).mp id, fun c => c.imp (ready_congr e).mpr id⟩

theorem stageEnd_congr (e : @Eq (BitVec 256) (h (SaltWire.seed z)) (h' (SaltWire.seed z))) {i j : ℕ}
    (ei : @Eq (BitVec 256) (h (SaltWire.index z h i)) (h' (SaltWire.index z h' i))) {l : Signer.Scan.Attached.Layer}
    {v : MachineState} : StageEnd z tree h mark i j l v ↔ StageEnd z tree h' mark i j l v := by
  unfold StageEnd
  constructor
  · rintro ⟨fs, old, d, p, a, b, c⟩
    exact ⟨fs, old, d, p, scanAt_congr e a, by rw [← ei]; exact b, c⟩
  · rintro ⟨fs, old, d, p, a, b, c⟩
    exact ⟨fs, old, d, p, scanAt_congr e.symm a, by rw [ei]; exact b, c⟩

theorem stop_congr (e : @Eq (BitVec 256) (h (SaltWire.seed z)) (h' (SaltWire.seed z))) {i j : ℕ}
    (ei : @Eq (BitVec 256) (h (SaltWire.index z h i)) (h' (SaltWire.index z h' i))) (s : Fin 3) {v : MachineState} :
    Stop z tree h mark i j s v ↔ Stop z tree h' mark i j s v := by
  unfold Stop
  exact or_congr (stageEnd_congr e ei) (or_congr (cut_congr e) (cut_congr e))

section LayerStops
variable {D : Finset Query} (s : Submission) (sk : SecretKey)
  (tree : Sample D → MachineState) (mark : Sample D → Mark)

/-- First lower-layer stop after the preceding boundary, with a fuel-limit sentinel. -/
def lowerStageStopTime (m : Message) (i j : ℕ) (layer : Fin 3)
    (start : Fin (CYCLE_LIMIT + 1)) (g : D → BitVec 256) : Fin (CYCLE_LIMIT + 1) :=
  Chain.boundedFirstAfter (fun table n => runAt s sk (m, table) n) CYCLE_LIMIT
    (fun _ execution => execution.exit ≠ .unfinished ∨
      Stop (entryOf s sk (m, g)) (tree (m, g)) (hashOf (m, g)) (mark (m, g)) i j layer
        execution.state) start g

theorem lower_stage_stop_ge (m : Message) (i j : ℕ) (layer : Fin 3)
    (start : Fin (CYCLE_LIMIT + 1)) (g : D → BitVec 256) :
    start.val ≤ (lowerStageStopTime s sk tree mark m i j layer start g).val :=
  Chain.le_boundedFirstAfter _ _ _ _ _

/-- Replay through the reference stop fixes the bounded first hit at a common start. -/
theorem lower_stage_stop_eq_of_prefix {m : Message} {i j : ℕ} {layer : Fin 3}
    {start : Fin (CYCLE_LIMIT + 1)} {g₁ g₂ : D → BitVec 256}
    (sameTree : tree (m, g₁) = tree (m, g₂))
    (sameMark : mark (m, g₁) = mark (m, g₂))
    (seed : @Eq (BitVec 256) (hashOf (m, g₁) (SaltWire.seed (entryOf s sk (m, g₁))))
      (hashOf (m, g₂) (SaltWire.seed (entryOf s sk (m, g₁)))))
    (scan : @Eq (BitVec 256) (hashOf (m, g₁) (scanQuery s sk i (m, g₁)))
      (hashOf (m, g₂) (scanQuery s sk i (m, g₂))))
    (prefix : ∀ n ≤ (lowerStageStopTime s sk tree mark m i j layer start g₁).val,
      runAt s sk (m, g₁) n = runAt s sk (m, g₂) n) :
    lowerStageStopTime s sk tree mark m i j layer start g₂ =
      lowerStageStopTime s sk tree mark m i j layer start g₁ := by
  unfold lowerStageStopTime
  apply Chain.boundedFirstAfter_eq_of_hit_iff
  intro n hn
  change (¬ runOpen s sk (m, g₁) n ∨ Stop (entryOf s sk (m, g₁)) (tree (m, g₁))
      (hashOf (m, g₁)) (mark (m, g₁)) i j layer (runState s sk (m, g₁) n)) ↔
    (¬ runOpen s sk (m, g₂) n ∨ Stop (entryOf s sk (m, g₁)) (tree (m, g₂))
      (hashOf (m, g₂)) (mark (m, g₂)) i j layer (runState s sk (m, g₂) n))
  unfold runOpen runState
  rw [prefix n hn, sameTree, sameMark]
  exact or_congr Iff.rfl (stop_congr seed scan layer)

/-- A completed lower-stage handoff occurs in an unfinished execution. -/
def lowerStageSuccess (m : Message) (i j : ℕ) (layer : Fin 3)
    (time : Fin (CYCLE_LIMIT + 1)) (g : D → BitVec 256) : Prop :=
  runOpen s sk (m, g) time.val ∧
    StageEnd (entryOf s sk (m, g)) (tree (m, g)) (hashOf (m, g)) (mark (m, g)) i j
      (layerOf layer) (runState s sk (m, g) time.val)

theorem lower_stage_success_congr {m : Message} {i j : ℕ} {layer : Fin 3}
    {time₁ time₂ : Fin (CYCLE_LIMIT + 1)} {g₁ g₂ : D → BitVec 256}
    (sameTree : tree (m, g₁) = tree (m, g₂))
    (sameMark : mark (m, g₁) = mark (m, g₂))
    (seed : @Eq (BitVec 256) (hashOf (m, g₁) (SaltWire.seed (entryOf s sk (m, g₁))))
      (hashOf (m, g₂) (SaltWire.seed (entryOf s sk (m, g₁)))))
    (scan : @Eq (BitVec 256) (hashOf (m, g₁) (scanQuery s sk i (m, g₁)))
      (hashOf (m, g₂) (scanQuery s sk i (m, g₂))))
    (execution : runAt s sk (m, g₁) time₁.val = runAt s sk (m, g₂) time₂.val) :
    lowerStageSuccess s sk tree mark m i j layer time₁ g₁ ↔
      lowerStageSuccess s sk tree mark m i j layer time₂ g₂ := by
  unfold lowerStageSuccess runOpen runState
  rw [execution, sameTree, sameMark]
  exact and_congr Iff.rfl (stageEnd_congr seed scan)

#print axioms lower_stage_success_congr
#print axioms lower_stage_stop_ge
#print axioms lower_stage_stop_eq_of_prefix
end LayerStops

#print axioms index_congr
#print axioms ready_congr
#print axioms cut_congr
#print axioms stageEnd_congr
#print axioms stop_congr

end
end Alias29.U2752.LogCap.Price
