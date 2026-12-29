import HT3LaunchInsert1282752

/-! Statement and proofs; built by the lead before landing.

The pair packet word 4 is the low half of the right record. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem pair_words_right_low {m : Mode} {u w : MachineState} {a : BitVec 256}
    (e : JoinedRecord u 0x48f7f8 0x4bbe20 0x4bbf88 a 1)
    (p : SiblingPair m u w (Frames.addr 128) 0x48f450 0x48f7f8) :
    TopHash.pairWords w 4 = a.extractLsb' 0 64 := by
  simp only [TopHash.pairWords]
  rw [p.right, p.keep _ (by decide)]
  exact e.lo

#print axioms pair_words_right_low
end Alias29.U2752.HT3.Launch
