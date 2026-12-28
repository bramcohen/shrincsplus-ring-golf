import HT3LaunchGroupFields2752

/-! Statement and proofs; built by the lead before landing.

Pushing the address of a frame below 824 onto a write list keeps the saved-link word out of it. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

theorem tip_link {j : Nat} {w : List Word} (hj : j < 824) (out : (0xb2000 : Word) ∉ w) :
    (0xb2000 : Word) ∉ Frames.addr j :: w := by
  have cur := Frames.addr_nat (j := j) (by omega)
  intro mem
  rcases List.mem_cons.mp mem with eq|rest
  · have t := congrArg BitVec.toNat eq
    change 0xb2000 = _ at t
    omega
  · exact out rest

#print axioms tip_link
end Alias29.U2752.HT3.Launch.Group
