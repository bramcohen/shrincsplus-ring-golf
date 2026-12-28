import HT3LiveBufferLow
import HT3LiveBufferHigh
import HT3LiveBufferAlign

/-! Statement and proofs; built by the lead before landing.

The triple buffer of a frame below 824 is a span of 72 bytes. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

theorem buf_span {j : Nat} (hj : j < 824) : TopHash.Span (buf j) 72 :=
  ⟨Nat.le_trans (by decide) (buf_low hj),Nat.le_trans (buf_high hj) (by decide),buf_align hj⟩

#print axioms buf_span
end Alias29.U2752.HT3.Launch.Group
