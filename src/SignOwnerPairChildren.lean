import SignMenuAfterPair
import SignOwnerJoinedLinks

/-! Statement and proofs; built by the lead before landing.

When the draw after the first pair took the long route of 39 steps, the first pair was matched and
its parent record was inserted: the pair of children read at the parent record is the pair of the
left record and the right record of the height. The draw writes only one counter word of the
grandparent. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Place)
open Stores
open Owner (Height)
open TopSeek
set_option autoImplicit false

variable {A : Word → Prop} {old decoded s v t : MachineState} {p : Place} {n b : Nat} {q : Hash}

theorem AfterPair.matched_children (r : AfterPair A old decoded p n b q s v t)
    (hx : t.getReg .x4 = (Route.height p).parentPtr + 64) :
    Scan.Lower.children t (Route.height p).parentRecord =
      ((Route.height p).leftRecord, (Route.height p).rightRecord) := by
  have hne : ∀ g : Height, g.parentRecord + 16 ≠ g.grand + 24 := by
    intro g; cases g <;> decide
  obtain ⟨w,pair,draw⟩ := r.previous
  rcases draw.choice with ⟨_,_,short,_,_⟩|⟨pc,_,_,_,mem⟩
  · exfalso
    have eq : atByte (Route.height p).firstFrame = (Route.height p).parentPtr + 64 :=
      short.symm.trans hx
    revert eq
    cases Route.height p <;> decide
  · rcases pair.outcome with ⟨_,um⟩|⟨w₂,k,_,_,_,_,joined⟩
    · exfalso
      have eq := um.pc.symm.trans pc
      revert eq
      cases Route.height p <;> decide
    · have c := joined.children
      have same : t.getMem ((Route.height p).parentRecord + 16) =
          w.getMem ((Route.height p).parentRecord + 16) := mem _ (hne _)
      unfold Scan.Lower.children at c ⊢
      dsimp only at c ⊢
      rw [same]
      exact c

#print axioms AfterPair.matched_children
end Alias29.U2752.Signer.Scan.Attached.Route
