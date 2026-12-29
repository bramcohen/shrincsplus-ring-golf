import HT3LiveReturn256Labels

/-! Statement and proofs; built by the lead before landing.

After the compare of the left partner at frame 128 following the return at frame 256, the cursor word is the next slot address. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem left_compared_cursor128 {m : Mode} {h : Hash} {s t v u w : MachineState}
    (a : Return256 m h s t v u) (c : LeftCompared m u w 128 0x48f470 0x48f7f8) :
    word w (Frames.addr 128) 28 = 0x48f818 := by
  obtain ⟨_,_,_,_,_,cursor⟩ := c.outcome.resolve_right (fun miss => miss.1 a.labels_agree)
  exact cursor.trans (by decide +kernel)

#print axioms left_compared_cursor128
end Alias29.U2752.HT3.Launch.Group
