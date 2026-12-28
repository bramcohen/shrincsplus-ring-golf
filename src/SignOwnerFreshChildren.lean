import SignMenuRouteNext

/-! Statement and proofs; built by the lead before landing.

A visit to owner two starts from a state whose register x4 holds the pointer to the parent record
plus 64: the visit to owner zero targets the first frame, so the target of owner two is the third one
and fixes the predecessor register. -/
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

theorem NextVisit.third_ptr {h : Height} {x w : MachineState} {k f z len o : Nat}
    (v : NextVisit h x w k f z len o) (ho : o = 2) :
    x.getReg .x4 = h.parentPtr + 64 := by
  have t := v.target
  generalize hp : x.getReg .x4 = p at t
  cases t with
  | again => exact absurd ho (by decide)
  | third => exact hp

#print axioms NextVisit.third_ptr
end Alias29.U2752.Signer.Scan.Attached.Route
