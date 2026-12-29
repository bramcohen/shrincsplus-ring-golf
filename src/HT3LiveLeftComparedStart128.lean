import HT3LaunchRefill1282752

/-! Statement and proofs; built by the lead before landing.

The compare of the left partner at frame 128 keeps the hash start word of the waiting state. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem LeftCompared.hash_start128 {m : Mode} {u w : MachineState} {d r : Word}
    (c : LeftCompared m u w 128 d r) (a : Waiting128 u) : TopHash.start w = 0x3c3030 := by
  have mem : w.getMem (Frames.addr 128) = u.getMem (Frames.addr 128) :=
    c.keep _ (by decide +kernel)
  have h0 : Frames.addr 128 + alignToDword (BitVec.ofNat 64 0) = Frames.addr 128 := by
    decide +kernel
  have s := a.start
  unfold TopSeek.word at s
  rw [h0] at s
  rw [TopHash.start, c.frame, mem]
  exact s

#print axioms LeftCompared.hash_start128
end Alias29.U2752.HT3.Launch.Group
