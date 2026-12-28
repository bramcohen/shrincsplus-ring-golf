import KeygenHandoffUntouched

/-! Statement and proofs; built by the lead before landing.

All words from the root through the byte before the first parent's STEP/CUR doubleword still agree with a single installation at the h-free keygen handoff. -/
namespace Alias29.U2752.KeygenPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.Launch
open TopBatch (read w)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

theorem Handoff0.beforeStep {sk : SecretKey} {s : MachineState} (a : Handoff0 sk s) :
    ∃ u v, HT3.Frames.Heap 823 u v ∧
      ∀ q, 0x92040 ≤ q → q < 0x96018 → read s q = read v q := by
  obtain ⟨u,v,heap,keep⟩ := a.untouched
  refine ⟨u,v,heap,fun q lo hi => ?_⟩
  have align : (alignToDword (w q)).toNat = q-q%8 := by
    rw [alignToDword_toNat,TopBatch.small (by omega)]
  have one : alignToDword (w q) ≠ HT3.Frames.addr 512 := by
    intro eq
    rw [eq] at align
    change 0x9a000 = _ at align
    omega
  have two : alignToDword (w q) ≠ HT3.Frames.addr 256 + 24 := by
    intro eq
    rw [eq] at align
    change 0x96018 = _ at align
    omega
  unfold TopBatch.read MachineState.getWord32
  rw [keep _ (by omega) (by omega) one two]

#print axioms Handoff0.beforeStep
end Alias29.U2752.KeygenPath
