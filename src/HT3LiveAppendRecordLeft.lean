import HT3LaunchReturn2562752

/-! Statement and proofs; built by the lead before landing.

After the pair append at frame 256, the new slot references the left child. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem append_record_left {m : Mode} {h : Hash} {t v u : MachineState}
    (a : Pair256 m t) (out : PairAppend m h t v u 1 1) :
    extractWord32 (u.getMem 0x48f480) 0 = 0x4bbb70 := by
  have e := out.record.left
  rw [a.slot, a.left] at e
  exact e

#print axioms append_record_left
end Alias29.U2752.HT3.Launch.Group
