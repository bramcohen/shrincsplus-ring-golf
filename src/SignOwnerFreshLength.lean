import SignMenuRouteNext

/-! Statement and proofs; built by the lead before landing.

A visit to owner two has length zero: the visit to owner zero targets the first frame with length
one, so the target of owner two is the third frame, whose list has length zero. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Place Mark)
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
open Stores
open Owner (Height Target NextReady)
set_option autoImplicit false

theorem NextVisit.third_length {h : Height} {x w : MachineState} {k f z len o : Nat}
    (v : NextVisit h x w k f z len o) (ho : o = 2) : len = 0 := by
  have t := v.target
  generalize hp : x.getReg .x4 = p at t
  cases t with
  | again => exact absurd ho (by decide)
  | third => rfl

#print axioms NextVisit.third_length
end Alias29.U2752.Signer.Scan.Attached.Route
