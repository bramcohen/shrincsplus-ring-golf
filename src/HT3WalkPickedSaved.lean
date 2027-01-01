import Top2752ScanFirst

/-! Statement and proofs; built by the lead before landing.

A picked first-pass offer keeps the saved signer return link. -/
namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
set_option autoImplicit false

theorem picked_saved {T : Leaves} {s t : MachineState} {a c : Tree} {ra : Word}
    (sv : TopCall.Saved s ra) (h : RootOut 0x5808 T s t (.picked a c)) :
    TopCall.Saved t ra := by
  have wl := root_kids.wl
  have wr := root_kids.wr
  obtain ⟨-, regs, mem, -⟩ := h
  exact ⟨(regs .x3 (by decide)).trans sv.ctrl,
    (mem _ (ctrl_touch wl) (ctrl_touch wr) ctrl_frame).trans sv.link⟩

#print axioms picked_saved
end Alias29.U2752.Top.Mem
