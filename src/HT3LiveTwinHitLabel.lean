import TopTwinsProbe
import TopSeekPartner

/-! Statement and proofs; built by the lead before landing.

A marked twin scan state leaves the label word at the slot held in register 8 as it was. -/
namespace Alias29.U2752.TopTwins
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem Marked.fresh_label {s t : MachineState} {p d : Word} (m : Marked s t p)
    (slot : s.getReg .x8 = d) : TopSeek.label t d = TopSeek.label s d := by
  unfold TopSeek.label TopSeek.word
  have a : alignToDword (BitVec.ofNat 64 24) = 24 := by decide
  have b : byteOffset (BitVec.ofNat 64 24) / 4 = 0 := by decide
  rw [a,b,m.2,slot,if_pos rfl,(flag_halves _).1]

#print axioms Marked.fresh_label
end Alias29.U2752.TopTwins
