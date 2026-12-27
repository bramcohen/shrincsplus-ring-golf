import SignOwnerLazyNext
import SignOwnerJoinedLinks

/-! Statement and proofs; built by the lead before landing.

When the third decision inserted a joined record and the draw that follows took the long route
of 39 steps, the pair of children read at the parent record is the pair of the third record and
the right record of the height: the joined insertion stored it, and the draw writes only one
counter word of the grandparent. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Place Mark)
open Stores
open Owner (Height)
open TopSeek
set_option autoImplicit false

variable {A : Word → Prop} {old d s v t u y : MachineState} {p : Place} {n b k : Nat} {q : Hash}

theorem AfterThird.revisit_children (a : AfterThird A old d p n b q s v t u y k) (hk : k = 39) :
    Scan.Lower.children y (Route.height p).parentRecord =
      (thirdRecord (Route.height p), (Route.height p).rightRecord) := by
  have ne : (Route.height p).seek ≠ loc (Route.height p).seek 18 := by cases Route.height p <;> decide
  have away : ∀ g : Height, ((g.parentRecord + 16).toNat < 0x101000 ∨
      0x103000 ≤ (g.parentRecord + 16).toNat) := by
    intro g; cases g <;> decide
  rcases a.before.outcome with ⟨o,m,pc⟩|⟨w,m,_,run,out⟩
  · exfalso
    rcases a.next.route with ⟨c,_⟩|⟨_,other,_⟩
    · omega
    · exact ne (pc.symm.trans other)
  · have c := out.children
    have same : y.getMem ((Route.height p).parentRecord + 16) =
        u.getMem ((Route.height p).parentRecord + 16) :=
      a.next.outside _ (away _)
    unfold Scan.Lower.children at c ⊢
    dsimp only at c ⊢
    rw [same]
    exact c

#print axioms AfterThird.revisit_children
end Alias29.U2752.Signer.Scan.Attached.Route
