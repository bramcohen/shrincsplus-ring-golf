import R9aPlaceResult2752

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
open Uniform2752.SignRows (Stages AddressStages)
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.PhysSelect (addrEq)
open Scan.TargetStages (S visit)

variable {sk : SecretKey} {m : Message} {h : Hash} {pair : Node × Node}
    {sa sb : Salt} {mark : Mark} {a b : BitVec 256} {p q : Place} {f g : Stage}

private theorem visitFlags (sk : SecretKey) (m : Message) (h : Hash)
    (sa : Salt) (a : BitVec 256) (p : Place) :
    let out := evalWithAnswerFn h (visit sk m sa a p)
    let t := S sk m sa a
    (out = Sum.inl Stage.third ↔ (t.r3 h p).2.1 = false) ∧
    (out = Sum.inl Stage.second ↔ (t.r3 h p).2.1 = true ∧ (t.r2 h p).2.1 = false) ∧
    (out = Sum.inl Stage.first ↔ (t.r3 h p).2.1 = true ∧ (t.r2 h p).2.1 = true ∧
      (t.r1 h p).2.1 = false) := by
  simp only [Scan.TargetStages.compose,Stages.compose_eval]
  unfold Stages.outcome
  generalize ((S sk m sa a).r3 h p).2.1 = X
  generalize ((S sk m sa a).r2 h p).2.1 = Y
  generalize ((S sk m sa a).r1 h p).2.1 = Z
  generalize ((S sk m sa a).r0 h p).2 = last
  cases X <;> cases Y <;> cases Z <;> cases last <;> simp

theorem upperSharedFailure
    (bad : evalWithAnswerFn h (visit sk m sa a p) = Sum.inl f)
    (shared : addrEq f q p) (upper : f ≠ Stage.owner) (sb : Salt) (b : BitVec 256) :
    evalWithAnswerFn h (visit sk m sb b q) = Sum.inl f := by
  have left := visitFlags sk m h sa a p
  have right := visitFlags sk m h sb b q
  cases f with
  | third =>
    change q.2.2.2 = p.2.2.2 at shared
    have flags := left.1.mp bad
    apply right.1.mpr
    simp only [Stages.r3,S,AddressStages.S,AddressStages.select_eval,shared] at flags ⊢
    exact flags
  | second =>
    change q.2.2 = p.2.2 at shared
    have flags := left.2.1.mp bad
    apply right.2.1.mpr
    simp only [Stages.r2,Stages.r3,S,AddressStages.S,AddressStages.select_eval,shared] at flags ⊢
    exact flags
  | first =>
    change q.2 = p.2 at shared
    have flags := left.2.2.mp bad
    apply right.2.2.mpr
    simp only [Stages.r1,Stages.r2,Stages.r3,S,AddressStages.S,AddressStages.select_eval,shared]
      at flags ⊢
    exact flags
  | owner => exact (upper rfl).elim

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

#print axioms visitFlags
#print axioms upperSharedFailure
#print axioms sharedFailure
#print axioms overlappingFailures
end Alias29.U2752.SignerLog.Reader.Replay
end
