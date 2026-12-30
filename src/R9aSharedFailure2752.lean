import R9aPlaceResult2752
import SignLogFailureReplay2752

/-! See R9aSharedFailure2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Reader.Replay
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf OracleComp
open Alias29.Contest.SaltWire (Salt)
open Alias29.Images.FieldTree (Node)
open Uniform2752.Digest (Place Mark pick)
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.PhysSelect (addrEq)
open Scan.TargetStages (visit)

variable {sk : SecretKey} {m : Message} {h : Hash} {pair : Node × Node}
    {sa sb : Salt} {mark : Mark} {a b : BitVec 256} {p q : Place} {f g : Stage}

theorem sharedFailure
    (root : evalWithAnswerFn h (Top.root Top.scanFull sk) = some pair)
    (left : pick mark a = some p) (right : pick mark b = some q)
    (bad : evalWithAnswerFn h (visit sk m sa a p) = Sum.inl f)
    (shared : addrEq f q p) (sb : Salt) :
    evalWithAnswerFn h (visit sk m sb b q) = Sum.inl f := by
  by_cases owner : f = Stage.owner
  · subst f
    change q = p at shared
    subst q
    exact (pickedVisitEq (m := m) root sb sa right left).trans bad
  · exact upperSharedFailure bad shared owner sb b

theorem overlappingFailures {c : BitVec 256} {r : Place}
    (root : evalWithAnswerFn h (Top.root Top.scanFull sk) = some pair)
    (left : pick mark a = some p) (right : pick mark b = some q)
    (both : pick mark c = some r)
    (bad : evalWithAnswerFn h (visit sk m sa a p) = Sum.inl f)
    (other : evalWithAnswerFn h (visit sk m sb b q) = Sum.inl g)
    (rp : addrEq f r p) (rq : addrEq g r q) :
    f = g ∧ addrEq f p q := by
  have eq : f = g := Sum.inl.inj
    ((sharedFailure root left both bad rp sa).symm.trans
      (sharedFailure root right both other rq sa))
  subst g
  refine ⟨rfl,?_⟩
  cases f <;> simp only [addrEq] at rp rq ⊢ <;> exact rp.symm.trans rq

#print axioms sharedFailure
#print axioms overlappingFailures
end Alias29.U2752.SignerLog.Reader.Replay
end
