import Uniform2752NonceMatchedCopies
import Uniform2752NonceVisibleBackground

/-! See ReaderMatchedWords2752.md. -/
namespace Uniform2752.Reader.ConcreteKernel
open Finset ShrincsGolf
open _root_.Alias29.U2752 (SignerLog)
open _root_.Alias29.U2754.Images (Bank)
open _root_.Alias29.Contest (extend)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open Short2755.Primary.RootGame.Alias29.External (Game)
open Short2755.Primary.RootGame.Alias29.External.Projection (Starts DigTab FibTab frame frame_eq)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open _root_.Uniform2752.Reader.Prep (Tags)
open Uniform2752.Reader.KernelMatch (rowBase oldEligible)
open Uniform2754.Compiler.Tape
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (Tp)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
open ReaderService.VisibleDesk
open scoped Classical

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 35000
attribute [local irreducible] Bank.book

variable {J Z B : Type} [Fintype Z] [DecidableEq J]
    (F : J → Failures) (T : Tags J Z) (a : Adversary SignerLog.sub.sizes) (D : Finset Query)
    (Q : ℕ) (R' : Type) [Fintype R'] (fresh' : Rows T a D R' → Bool)
    (same' : ∀ b l,
      Fintype.card {e : Rows T a D R' // rowBase T a D R' e = b ∧ oldEligible F T a D R' e = l} =
      Fintype.card {e : Rows T a D R' // rowBase T a D R' e = b ∧ fresh' e = l})
    (label : Rows T a D R' → B) (dummy : Rows T a D R' → ↥msgCoordinates → BitVec 256)
    (selector : Rows T a D R' → FibTab) (tags : B → TagRecord D)

theorem matched_hash_unframed_live
    (decode : LiveTagDecode T a D R' fresh' label dummy selector tags)
    (u v : Member F T a D (Tp (min 4 (Q - 2)) × R')) (q : Query) (fr : frame q = none) :
    letI := liftedMemberTab2752 F T a D Q R' fresh' same'
    label (freshAtMember F T a D Q R' fresh' same' u) =
      label (freshAtMember F T a D Q R' fresh' same' v) →
    ordinaryHash u q = ordinaryHash v q := by
  intro inst same
  letI := liftedMemberTab2752 F T a D Q R' fresh' same'
  let y := freshAtMember F T a D Q R' fresh' same' u
  let z := freshAtMember F T a D Q R' fresh' same' v
  have hy : fresh' y = true := freshAtMember_live F T a D Q R' fresh' same' u
  have hz : fresh' z = true := freshAtMember_live F T a D Q R' fresh' same' v
  have tagEq : freshTag T a D R' dummy selector y = freshTag T a D R' dummy selector z :=
    (decode y hy).symm.trans ((congrArg tags same).trans (decode z hz))
  by_cases hq : q ∈ D
  · have off : q ∉ msgCoordinates := by
      intro member
      unfold msgCoordinates at member
      obtain ⟨l,_,eq⟩ := Finset.mem_image.mp member
      have look : frame q = some l := frame_eq.mpr eq.symm
      rw [fr] at look
      contradiction
    have tabEq := congrFun (congrArg TagRecord.spliced tagEq) (⟨q,hq⟩ : D)
    change extend D ∅ y.2.2.1 q = extend D ∅ z.2.2.1 q
    simpa only [extend, dif_pos hq, freshTag, spliceMsg, dif_neg off] using tabEq
  · simp only [ordinaryHash, extend, dif_neg hq]

theorem matched_hash_unframed
    (decode : ∀ y, tags (label y) = freshTag T a D R' dummy selector y)
    (u v : Member F T a D (Tp (min 4 (Q - 2)) × R')) (q : Query) (fr : frame q = none) :
    letI := liftedMemberTab2752 F T a D Q R' fresh' same'
    label (freshAtMember F T a D Q R' fresh' same' u) =
      label (freshAtMember F T a D Q R' fresh' same' v) →
    ordinaryHash u q = ordinaryHash v q :=
  matched_hash_unframed_live F T a D Q R' fresh' same' label dummy selector tags (fun y _ => decode y) u v q fr

def GateHeader (q : Query) : Prop :=
  q.2.toNat % 256 = 0 ∨ q.2.toNat % 256 = 4 ∨ q.2.toNat % 256 = 231

theorem matchedWords_of_gate_headers_live
    (decode : LiveTagDecode T a D R' fresh' label dummy selector tags)
    (H : Rows T a D R' → Starts × DigTab) (G : Rows T a D R' → Game _root_.Alias29.Digest.Answer)
    (d : DirectData (Member F T a D (Tp (min 4 (Q - 2)) × R'))) (hb : Bank.book ⊆ D) :
    letI := liftedMemberTab2752 F T a D Q R' fresh' same'
    let xs := matchedCopies F T a D Q R' fresh' same' H G label
    (∀ b E q, GateHeader q → Compatible (WordAt (fun i => paidCopy d hb Q (xs i)) b E q)) →
    ∀ b E q, Compatible (WordAt (fun i => paidCopy d hb Q (xs i)) b E q) := by
  intro inst xs remaining b E q
  letI := liftedMemberTab2752 F T a D Q R' fresh' same'
  by_cases h : GateHeader q
  · exact remaining b E q h
  · have zero : q.2.toNat % 256 ≠ 0 := fun e => h (.inl e)
    have four : q.2.toNat % 256 ≠ 4 := fun e => h (.inr (.inl e))
    have ring : q.2.toNat % 256 ≠ 231 := fun e => h (.inr (.inr e))
    apply words_of_optional
    rintro x y ⟨fr,_,i,es,_,bi,_,rfl⟩ ⟨_,_,j,fs,_,bj,_,rfl⟩
    rw [ordinaryRule_of_ungated d hb (xs i) es q zero four ring,
      ordinaryRule_of_ungated d hb (xs j) fs q zero four ring]
    exact congrArg some
      (matched_hash_unframed_live F T a D Q R' fresh' same' label dummy selector tags decode
        i.1 j.1 q fr (bi.trans bj.symm))

theorem matchedWords_of_gate_headers
    (decode : ∀ y, tags (label y) = freshTag T a D R' dummy selector y)
    (H : Rows T a D R' → Starts × DigTab) (G : Rows T a D R' → Game _root_.Alias29.Digest.Answer)
    (d : DirectData (Member F T a D (Tp (min 4 (Q - 2)) × R'))) (hb : Bank.book ⊆ D) :
    letI := liftedMemberTab2752 F T a D Q R' fresh' same'
    let xs := matchedCopies F T a D Q R' fresh' same' H G label
    (∀ b E q, GateHeader q → Compatible (WordAt (fun i => paidCopy d hb Q (xs i)) b E q)) →
    ∀ b E q, Compatible (WordAt (fun i => paidCopy d hb Q (xs i)) b E q) :=
  matchedWords_of_gate_headers_live F T a D Q R' fresh' same' label dummy selector tags (fun y _ => decode y) H G d hb

#print axioms matched_hash_unframed_live
#print axioms matched_hash_unframed
#print axioms matchedWords_of_gate_headers_live
#print axioms matchedWords_of_gate_headers
end
end Uniform2752.Reader.ConcreteKernel
