import SignOwnerThirdTipWord
import SignOwnerFields

/-! Statement and proofs; built by the lead before landing.

At the observed owner tip (the final state with its x17 register set to the chosen pointer) both
half children of the third menu are in the menu whenever that register equals the returned
destination: the tip keeps the destination plus 16 word of the final state, which is the word at
the return of the menu. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Place)
open Stores
open Owner (Height Target)
set_option autoImplicit false

variable {A : Word → Prop} {old d s v t u y : MachineState} {p : Place} {n b k : Nat} {q : Hash}

theorem AfterThird.returned_tip_halves (a : AfterThird A old d p n b q s v t u y k)
    (r : Nat) (ps : Lower.Pairs) :
    ∃ m m' x k₀ f z len o, OwnerMenu.Entry m (Route.height p).tip f z len ∧
      OwnerMenu.Result q m m' t (Route.height p).tip f z len ∧
      Target (Route.height p) x k₀ f z len o ∧
      ((OwnerCodec.tip r ps y).getReg .x17 = (OwnerMenu.args m f z len).dest →
        ∀ c : Bool, PathWire.InMenu
          (Reveal.Opening.Row.half.child (OwnerCodec.tip r ps y)
            ((OwnerCodec.tip r ps y).getReg .x17) c)) := by
  obtain ⟨m,m',x,k₀,f,z,len,o,e,out,tg,same⟩ := a.returned_tip_word
  refine ⟨m,m',x,k₀,f,z,len,o,e,out,tg,fun hx c => ?_⟩
  have keep : (OwnerCodec.tip r ps y).getMem ((OwnerMenu.args m f z len).dest + 16) =
      y.getMem ((OwnerMenu.args m f z len).dest + 16) := by
    simp only [OwnerCodec.tip]
    rfl
  exact out.half_inMenu_later e (keep.trans same) hx c

#print axioms AfterThird.returned_tip_halves
end Alias29.U2752.Signer.Scan.Attached.Route
