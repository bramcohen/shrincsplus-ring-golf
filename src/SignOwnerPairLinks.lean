import SignMenuAfterPair
import SignOwnerInsertFrame

/-! Statement and proofs; built by the lead before landing.

The first pair visits two menus. The word at the destination plus 16 of each of the two menu calls
holds both half links of that menu. Neither the comparison, the optional insertion of the joined
record nor the draw writes it: the word of the first menu is kept from its return to the end of the
pair, and the word of the second menu is kept from the second return to the end of the pair. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Place)
open Stores
open Owner (Height)
set_option autoImplicit false

variable {A : Word → Prop} {old decoded s v t : MachineState} {p : Place} {n b : Nat} {q : Hash}

private theorem linkPlace (h : Height) (m : MachineState) :
    (0x103000 ≤ ((OwnerMenu.args m h.firstFrame h.firstList 0).dest + 16).toNat ∧
      (OwnerMenu.args m h.firstFrame h.firstList 0).dest + 16 ≠ h.parentPtr ∧
      (((OwnerMenu.args m h.firstFrame h.firstList 0).dest + 16).toNat < h.parentRecord.toNat ∨
        h.parentRecord.toNat + 32 ≤ ((OwnerMenu.args m h.firstFrame h.firstList 0).dest + 16).toNat) ∧
      h.firstList ≤ ((OwnerMenu.args m h.firstFrame h.firstList 0).dest + 16).toNat ∧
      ((OwnerMenu.args m h.firstFrame h.firstList 0).dest + 16).toNat < h.firstList + 32) ∧
    (0x103000 ≤ ((OwnerMenu.args m h.secondFrame h.secondList 0).dest + 16).toNat ∧
      (OwnerMenu.args m h.secondFrame h.secondList 0).dest + 16 ≠ h.parentPtr ∧
      (((OwnerMenu.args m h.secondFrame h.secondList 0).dest + 16).toNat < h.parentRecord.toNat ∨
        h.parentRecord.toNat + 32 ≤ ((OwnerMenu.args m h.secondFrame h.secondList 0).dest + 16).toNat)) := by
  unfold OwnerMenu.args
  dsimp only
  clear m
  cases h <;> decide

theorem AfterPair.pair_links (r : AfterPair A old decoded p n b q s v t) :
    ∃ m₁ l₁ w₁ m₂ l₂ w₂,
      OwnerMenu.Entry m₁ (Route.height p).tip (Route.height p).firstFrame
        (Route.height p).firstList 0 ∧
      OwnerMenu.Result q m₁ l₁ w₁ (Route.height p).tip (Route.height p).firstFrame
        (Route.height p).firstList 0 ∧
      OwnerMenu.Entry m₂ (Route.height p).tip (Route.height p).secondFrame
        (Route.height p).secondList 0 ∧
      OwnerMenu.Result q m₂ l₂ w₂ (Route.height p).tip (Route.height p).secondFrame
        (Route.height p).secondList 0 ∧
      t.getMem ((OwnerMenu.args m₁ (Route.height p).firstFrame (Route.height p).firstList 0).dest + 16) =
        w₁.getMem ((OwnerMenu.args m₁ (Route.height p).firstFrame (Route.height p).firstList 0).dest + 16) ∧
      t.getMem ((OwnerMenu.args m₂ (Route.height p).secondFrame (Route.height p).secondList 0).dest + 16) =
        w₂.getMem ((OwnerMenu.args m₂ (Route.height p).secondFrame (Route.height p).secondList 0).dest + 16) := by
  have base : ∃ w₂, Second A old decoded p n b q s v w₂ ∧
      ∀ X : Word, 0x103000 ≤ X.toNat → X ≠ (Route.height p).parentPtr →
        (X.toNat < (Route.height p).parentRecord.toNat ∨
          (Route.height p).parentRecord.toNat + 32 ≤ X.toNat) → t.getMem X = w₂.getMem X := by
    obtain ⟨w,pair,draw⟩ := r.previous
    rcases pair.outcome with ⟨comp,_⟩|⟨w',k,comp,_,_,_,joined⟩
    · obtain ⟨w₂,sec,_,cmp,_⟩ := comp.trace
      exact ⟨w₂,sec,fun X far _ _ =>
        (draw.outside X (Or.inr far)).trans (cmp.outside X (Or.inr far))⟩
    · obtain ⟨w₂,sec,_,cmp,_⟩ := comp.trace
      exact ⟨w₂,sec,fun X far ne ap =>
        (draw.outside X (Or.inr far)).trans
          ((joined.keep_outside X (by omega) ne ap).trans (cmp.outside X (Or.inr far)))⟩
  obtain ⟨w₂,sec,H⟩ := base
  obtain ⟨z,y,k,first,_,visit,right,back⟩ := sec.trace
  obtain ⟨x,l,_,_,fv,left⟩ := first.trace
  obtain ⟨⟨a1,a2,a3,a4,a5⟩,b1,b2,b3⟩ := linkPlace (Route.height p) x
  obtain ⟨⟨c1,c2,c3,c4,c5⟩,d1,d2,d3⟩ := linkPlace (Route.height p) y
  exact ⟨x,l,z,y,k,w₂,fv.entry,left,visit.entry,right,
    (H _ a1 a2 a3).trans (back.left _ a4 a5), H _ d1 d2 d3⟩

#print axioms AfterPair.pair_links
end Alias29.U2752.Signer.Scan.Attached.Route
