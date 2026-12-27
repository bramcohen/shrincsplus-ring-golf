import SignOwnerLazyNext
import SignOwnerInsertFrame
import SignMenuTipWord

/-! Statement and proofs; built by the lead before landing.

The third menu call returns at the state `t` with its entry and its result. The word at the
destination plus 16 of that menu holds both half links of the menu; it lies above `0x103000`,
away from the node frame and from the parent record. The dispatch, the optional insertion of the
joined record and the draw keep it, so the word at the final state is the word at `t`. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Place)
open Stores
open Owner (Height Target)
set_option autoImplicit false

variable {A : Word → Prop} {old d s v t u y : MachineState} {p : Place} {n b k : Nat} {q : Hash}

private theorem tipWordPlace {h : Height} {x : Word} {k f z len o : Nat}
    (tg : Target h x k f z len o) (m : MachineState) :
    0x103000 ≤ ((OwnerMenu.args m f z len).dest + 16).toNat ∧
    (OwnerMenu.args m f z len).dest + 16 ≠ h.parentPtr ∧
    (((OwnerMenu.args m f z len).dest + 16).toNat < h.parentRecord.toNat ∨
      h.parentRecord.toNat + 32 ≤ ((OwnerMenu.args m f z len).dest + 16).toNat) := by
  unfold OwnerMenu.args
  dsimp only
  clear m
  cases tg <;> cases h <;> decide

theorem Third.tip_word (r : Third A old d p n b q s v t) :
    ∃ m m' x k f z len o, OwnerMenu.Entry m (Route.height p).tip f z len ∧
      OwnerMenu.Result q m m' t (Route.height p).tip f z len ∧
      Target (Route.height p) x k f z len o ∧
      0x103000 ≤ ((OwnerMenu.args m f z len).dest + 16).toNat ∧
      (OwnerMenu.args m f z len).dest + 16 ≠ (Route.height p).parentPtr ∧
      (((OwnerMenu.args m f z len).dest + 16).toNat < (Route.height p).parentRecord.toNat ∨
        (Route.height p).parentRecord.toNat + 32 ≤ ((OwnerMenu.args m f z len).dest + 16).toNat) := by
  obtain ⟨x₀,m,m',k,f,z,len,o,_,visit,_,_,_,out,_⟩ := r.trace
  obtain ⟨a₁,a₂,a₃⟩ := tipWordPlace visit.target m
  exact ⟨m,m',_,k,f,z,len,o,visit.entry,out,visit.target,a₁,a₂,a₃⟩

theorem AfterThird.returned_tip_word (a : AfterThird A old d p n b q s v t u y k) :
    ∃ m m' x k₀ f z len o, OwnerMenu.Entry m (Route.height p).tip f z len ∧
      OwnerMenu.Result q m m' t (Route.height p).tip f z len ∧
      Target (Route.height p) x k₀ f z len o ∧
      y.getMem ((OwnerMenu.args m f z len).dest + 16) =
        t.getMem ((OwnerMenu.args m f z len).dest + 16) := by
  rcases a.before.outcome with ⟨o₁,disp,_⟩|⟨w,disp,_,_,joined⟩
  · obtain ⟨m,m',x,k₀,f,z,len,o,e,out,tg,far,ne,apart⟩ := disp.source.tip_word
    refine ⟨m,m',x,k₀,f,z,len,o,e,out,tg,?_⟩
    rw [a.next.outside _ (Or.inr far),disp.decision.outside _ (Or.inr far)]
  · obtain ⟨m,m',x,k₀,f,z,len,o,e,out,tg,far,ne,apart⟩ := disp.source.tip_word
    refine ⟨m,m',x,k₀,f,z,len,o,e,out,tg,?_⟩
    rw [a.next.outside _ (Or.inr far),
      joined.keep_outside _ (by omega) ne apart,disp.decision.outside _ (Or.inr far)]

#print axioms AfterThird.returned_tip_word
end Alias29.U2752.Signer.Scan.Attached.Route
