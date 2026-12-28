import HT3LaunchGroupFields2752

/-! Statement and proofs; built by the lead before landing.

A valid slot destination is a span of 32 bytes in the sense of the seek code. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

theorem slot_seek_span {d : Word} (ok : slotOK d) : TopSeek.Span d 32 :=
  ⟨ok.2.2,(slot_span ok).hi⟩

#print axioms slot_seek_span
end Alias29.U2752.HT3.Launch.Group
