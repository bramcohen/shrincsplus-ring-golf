import Uniform2752KeygenHandoff
import HT3LaunchBranchFields2752

/-! Statement and proofs; built by the lead before landing.

The fields for descending through frames 128 and 257 hold at every h-free keygen handoff: they are
recovered from the installed frame table and the first return to seek, which `Handoff0.shape` carries
exactly as the loaded entry did. -/
namespace Alias29.U2752.KeygenPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.Launch
open HT3.Frames (addr)
open TopSeek (word word_eq_getWord32)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

theorem Handoff0.branch_fields {sk : SecretKey} {w : MachineState} (a : Handoff0 sk w) :
    BranchFields w := by
  obtain ⟨_,_,_,stored,parent⟩ := a.shape
  obtain ⟨_,v,heap,mem⟩ := stored.snapshot.init
  have rd (i off : Nat) (al : (addr i).toNat % 8 = 0)
      (ok : let q := addr i + alignToDword (BitVec.ofNat 64 off)
            0x92040 ≤ q.toNat ∧ q.toNat < 0x9ee00 ∧ q ≠ addr 512 ∧ q ≠ addr 256 + 24) :
      word w (addr i) off = (v.getWord32 (addr i + BitVec.ofNat 64 off)).zeroExtend 64 := by
    obtain ⟨lo,hi,tip,cur⟩ := ok
    rw [← word_eq_getWord32 al,word,word,parent.keep _ tip cur,mem _ lo hi]
  have p := heap.readback 128 (by decide) (by decide)
  have q := heap.readback 257 (by decide) (by decide)
  refine ⟨?_,?_,?_,?_,?_,?_,(parent.retained _ (by decide)).trans stored.snapshot.root,
    parent.mode⟩
  · rw [rd _ _ (by decide) (by decide),rd _ _ (by decide) (by decide)]
    rw (config := { transparency := .default }) [p.finish,p.limit]
    decide +kernel
  · rw [rd _ _ (by decide) (by decide),rd _ _ (by decide) (by decide)]
    rw (config := { transparency := .default }) [q.finish,q.limit]
    decide +kernel
  · exact (rd 128 16 (by decide) (by decide)).trans (congrArg (BitVec.zeroExtend 64) p.left)
  · exact (rd 257 16 (by decide) (by decide)).trans (congrArg (BitVec.zeroExtend 64) q.left)
  · exact (rd 257 24 (by decide) (by decide)).trans (congrArg (BitVec.zeroExtend 64) q.step)
  · exact (rd 257 28 (by decide) (by decide)).trans (congrArg (BitVec.zeroExtend 64) q.cur)

#print axioms Handoff0.branch_fields
end Alias29.U2752.KeygenPath
