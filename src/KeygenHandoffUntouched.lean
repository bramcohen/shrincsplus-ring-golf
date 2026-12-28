import Uniform2752KeygenHandoff

/-! Statement and proofs; built by the lead before landing.

Only the first tip's START/END and the first parent's STEP/CUR doublewords can differ from the installed table at the h-free keygen handoff. -/
namespace Alias29.U2752.KeygenPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.Launch
open TopBatch (read w)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

theorem Handoff0.untouched {sk : SecretKey} {t : MachineState} (a : Handoff0 sk t) :
    ∃ u v, HT3.Frames.Heap 823 u v ∧ ∀ q : Word, 0x92040 ≤ q.toNat → q.toNat < 0x9ee00 →
      q ≠ HT3.Frames.addr 512 → q ≠ HT3.Frames.addr 256 + 24 → t.getMem q = v.getMem q := by
  obtain ⟨_,_,_,stored,parent⟩ := a.shape
  obtain ⟨u,v,heap,keep⟩ := stored.snapshot.init
  exact ⟨u,v,heap,fun q lo hi one two => (parent.keep q one two).trans (keep q lo hi)⟩

#print axioms Handoff0.untouched
end Alias29.U2752.KeygenPath
