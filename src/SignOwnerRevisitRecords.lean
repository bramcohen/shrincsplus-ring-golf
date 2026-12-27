import SignOwnerRevisitChildren
import SignOwnerRecordFirst
import SignOwnerThirdRevisit

/-! Statement and proofs; built by the lead before landing.

When the third decision inserted a joined record and the draw took the long route of 39 steps, the
two children of the parent record are the third record and the right record of the height, and
both are complete menu records at the resumed state: they were complete at the revisit of the first
owner, and neither the dispatch, the insertion nor the draw touches their three words. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Place)
open Stores
open Owner (Height)
open TopSeek
set_option autoImplicit false

variable {A : Word → Prop} {old d s v t u y : MachineState} {p : Place} {n b k : Nat} {q : Hash}

theorem AfterThird.revisit_records (a : AfterThird A old d p n b q s v t u y k) (hk : k = 39) :
    (∃ a₁ a₂ : BitVec 256, MenuRecord y (thirdRecord (Route.height p)) a₁ ∧
      MenuRecord y (Route.height p).rightRecord a₂) ∧
    Scan.Lower.children y (Route.height p).parentRecord =
      (thirdRecord (Route.height p), (Route.height p).rightRecord) := by
  refine ⟨?_,a.revisit_children hk⟩
  have ne : (Route.height p).seek ≠ loc (Route.height p).seek 18 := by
    cases Route.height p <;> decide
  rcases a.before.outcome with ⟨o,m,pc⟩|⟨w,m,_,_,out⟩
  · exfalso
    rcases a.next.route with ⟨c,_⟩|⟨_,other,_⟩
    · omega
    · exact ne (pc.symm.trans other)
  · obtain ⟨_,_,_,left⟩ := (m.revisit rfl).left
    obtain ⟨_,_,_,_,right⟩ := (m.revisit rfl).right
    exact ⟨_,_,(left.keep_away (h := Route.height p) (by simp) (m.decision.outside · ·)).carry_third (h := Route.height p) (by simp) out a.next,
      (right.keep_away (h := Route.height p) (by simp) (m.decision.outside · ·)).carry_third (h := Route.height p) (by simp) out a.next⟩

#print axioms AfterThird.revisit_records
end Alias29.U2752.Signer.Scan.Attached.Route
