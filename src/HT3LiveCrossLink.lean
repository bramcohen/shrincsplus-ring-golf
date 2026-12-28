import HT3LiveCrossLinkApart

/-! Statement and proofs; built by the lead before landing.

A write list that excludes the saved-link word still excludes it after the step word of a frame below 412
is added. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

theorem live_cross_link {w : List Word} {j : Nat} (hj : j < 412) (link : (0xb2000 : Word) ∉ w) :
    (0xb2000 : Word) ∉ across w j := by
  intro mem
  unfold across at mem
  rcases List.mem_cons.mp mem with eq|rest
  · exact live_cross_link_apart hj eq
  · exact link rest

#print axioms live_cross_link
end Alias29.U2752.HT3.Launch.Group
