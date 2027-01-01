import TopReturn2752
import SignSelectedSetup

/-! Statement and proofs; built by the lead before landing.

A returned top call leaves the two selected records, and so the chosen pair, as they were before the call. -/
namespace Alias29.U2752.Signer.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree (Node)
set_option autoImplicit false

theorem chosenPair_returned {s t : MachineState} {ra status : Word}
    {p : _}
    (out : Alias29.U2752.TopCall.Returned s t ra status p) : chosenPair t = chosenPair s := by
  have g (a : Word) : t.getMem a = s.getMem a := by simp only [MachineState.getMem, out.mem]
  have h17 : t.getReg .x17 = s.getReg .x17 := out.regs .x17 (by decide)
  have h18 : t.getReg .x18 = s.getReg .x18 := out.regs .x18 (by decide)
  simp only [chosenPair, g, h17, h18]

#print axioms chosenPair_returned
end Alias29.U2752.Signer.Scan
