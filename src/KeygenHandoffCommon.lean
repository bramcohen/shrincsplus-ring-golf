import KeygenHandoffInitial
import KeygenHandoffBeforeStep
import HT3GrandchildKeygen2752

/-! Statement and proofs; built by the lead before landing.

The same installed heap supplies the previously used root headers, the last grandchild's extra fields
and the two pending START words at the h-free keygen handoff: the words below the first parent's
STEP and CUR doubleword agree with a single installation. -/
namespace Alias29.U2752.KeygenPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.Launch
open TopBatch (read w)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

theorem Handoff0.common {sk : SecretKey} {s : MachineState} (a : Handoff0 sk s) :
    HT3.Before.Initial s 0x1020 ∧ ∃ u v, HT3.Frames.Heap 823 u v ∧
      (∀ q ∈ 0x920f4 :: HT3.Before.fixed, read s q = read v q) ∧ HT3.Grandchild.Same v s := by
  obtain ⟨u,v,heap,words⟩ := a.beforeStep
  have root : ∀ q ∈ 0x920f4 :: HT3.Before.fixed, 0x92040 ≤ q ∧ q < 0x96018 := by decide
  have extra : ∀ q ∈ HT3.Grandchild.extra, 0x92040 ≤ q ∧ q < 0x96018 := by decide
  exact ⟨a.initial.1,u,v,heap,fun q hq => words q (root q hq).1 (root q hq).2,
    fun q hq => words q (extra q hq).1 (extra q hq).2⟩

#print axioms Handoff0.common
end Alias29.U2752.KeygenPath
