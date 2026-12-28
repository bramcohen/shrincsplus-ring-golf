import SignOwnerThirdTipHalves
import SignPathSelected

/-! Statement and proofs; built by the lead before landing.

The returned owner tip keeps its eight menu witnesses; once its pointer register equals the returned
destination, the quarter children of the selected half being in the menu gives the menu links at that
tip. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Place)
open Stores
open Owner (Height Target)
open OwnerCodec (tip)
open Reveal.Opening (half)
set_option autoImplicit false

variable {A : Word → Prop} {old d s v t u y : MachineState} {p : Place} {n b k : Nat} {q : Hash}

theorem AfterThird.returned_tip_opening (a : AfterThird A old d p n b q s v t u y k)
    (K : Fin 4) (r : Nat) :
    ∃ m m' x k₀ f z len o, OwnerMenu.Entry m (Route.height p).tip f z len ∧
      OwnerMenu.Result q m m' t (Route.height p).tip f z len ∧
      Target (Route.height p) x k₀ f z len o ∧
      ((tip r (PathWire.observed K r y) y).getReg .x17 = (OwnerMenu.args m f z len).dest →
        (∀ c : Bool, PathWire.InMenu (Reveal.Opening.Row.quarter.child
          (tip r (PathWire.observed K r y) y) (half (tip r (PathWire.observed K r y) y)) c)) →
        PathWire.MenuLinks (tip r (PathWire.observed K r y) y)) := by
  obtain ⟨m,m',x,k₀,f,z,len,o,e,out,tg,halves⟩ := a.returned_tip_halves r (PathWire.observed K r y)
  exact ⟨m,m',x,k₀,f,z,len,o,e,out,tg,fun hx quarters => ⟨halves hx,quarters⟩⟩

#print axioms AfterThird.returned_tip_opening
end Alias29.U2752.Signer.Scan.Attached.Route
