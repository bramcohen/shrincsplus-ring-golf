import SignLogCapMeterJoin2752

namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists)
open Alias29.U2752.TopBatch.Next (clob)
set_option autoImplicit false

variable {im : Image} {b : Word}
def joinSteps2 (P : Nat) : Nat :=
  completeSteps P + (11 + (8 * (HT3.Frames.capacity (2 * P) *
    (HT3.Frames.capacity (2 * P + 1) + 1)) + hitB P * HT3.Frames.capacity P) +
    (8 * HT3.Frames.capacity P + 10))


theorem Meter.ExactCost.fair {c : ExecCost} (h : Meter.ExactCost c) :
    Fair c := by
  unfold Meter.ExactCost at h
  unfold Fair
  omega

theorem meter_join_le (P : Nat) : Meter.joinSteps2 P ≤ joinSteps2 P := by
  have bound (C X : Nat) :
      (C+X+1)*(200+4*X+7*C)+100 ≤ (2*(C+X)+3)*(100+8*X+7*C) := by
    calc
      _ ≤ _ + ((C+X+1)*(12*X+7*C)+8*X+7*C) := Nat.le_add_right _ _
      _ = _ := by ring
  unfold Meter.joinSteps2 joinSteps2
  exact Nat.add_le_add_right (bound (capAt P)
    (HT3.Frames.capacity (2*P) + HT3.Frames.capacity (2*P+1))) _

variable {T : Leaves} {P : Nat} {H : Heap}

theorem join_batch2 (c : HT3.Matched.Blocks im b) (hP : 2 ≤ P) (hP2 : P < 412) {s : MachineState}
    (h : JoinPre b T P H s) :
    SimRun im s (batchNode T P H) (joinSteps2 P)
      (fun u H' cost => (JoinBatchOut b T P s u H' cost ∧
        cost.blocks ≤ 2 * HT3.Frames.capacity P) ∧ Completed H P H') := by
  refine (Meter.join_batch2 c hP hP2 h).conseq (meter_join_le P) ?_
  rintro u R cost ⟨⟨o,blocks⟩,done⟩ _
  exact ⟨⟨⟨o.pc,o.frame,o.mode,o.env,o.fin,o.regs,o.mem,o.fair.fair⟩,blocks⟩,done⟩

#print axioms Meter.ExactCost.fair
#print axioms meter_join_le
#print axioms join_batch2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
theorem join_allowance : ∀ P, P < 412 → 2 ≤ P → joinSteps2 P ≤ joinSteps P := by
  decide +kernel

theorem join_batch (c : HT3.Matched.Blocks im b) (hP : 2 ≤ P) (hP2 : P < 412) {s : MachineState}
    (h : JoinPre b T P H s) :
    SimRun im s (batchNode T P H) (joinSteps P)
      (fun u H' cost => JoinBatchOut b T P s u H' cost ∧ Completed H P H') := by
  refine (join_batch2 c hP hP2 h).conseq (join_allowance P hP2 hP) ?_
  rintro _ _ _ ⟨⟨out,_⟩,done⟩ _
  exact ⟨out,done⟩

#print axioms join_allowance
#print axioms join_batch
end Alias29.U2752.Top.Mem
