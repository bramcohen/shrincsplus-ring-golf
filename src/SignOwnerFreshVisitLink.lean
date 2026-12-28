import SignOwnerFreshLinkKeep
import SignMenuRouteNext

/-! Statement and proofs; built by the lead before landing.

A visit to owner two enters the third owner menu at the frame and list of the height with length zero, so
the word at the parent record plus 16 after the menu result is the word before the visit. -/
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

theorem NextVisit.parent_link {h : Height} {x w m t : MachineState} {k f z len o : Nat} {q : Hash}
    (v : NextVisit h x w k f z len o) (ho : o = 2)
    (out : OwnerMenu.Result q w m t h.tip f z len) :
    t.getMem (h.parentRecord + 16) = x.getMem (h.parentRecord + 16) := by
  have tg := v.target
  generalize hp : x.getReg .x4 = p at tg
  have key : f = h.thirdFrame ∧ z = h.thirdList ∧ len = 0 := by
    cases tg with
    | again => exact absurd ho (by decide)
    | third => exact ⟨rfl,rfl,rfl⟩
  obtain ⟨rfl,rfl,rfl⟩ := key
  exact (OwnerMenu.Result.parent_link_third out v.entry).trans (congrFun v.mem _)

#print axioms NextVisit.parent_link
end Alias29.U2752.Signer.Scan.Attached.Route
