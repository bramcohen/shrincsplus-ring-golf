import ReaderEarlierPaidMask2752
import Uniform2752NonceAwayVector

/-! The focused owner word comparisons shared by both exit cases. -/
namespace Uniform2752.Reader.PaidCylinder
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open _root_.Alias29.Shortage (Ans)
open _root_.Alias29.U2752 (legacy2752)
open _root_.Alias29.U2752.MaskClasses (row2752)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Isolated (focusedEntry)
open _root_.Uniform2752.Reuse.Mask (layoutDeep)
open _root_.Uniform2752.Reuse.Mask.LogRows (Uo₀ ownerExitAt)
open _root_.Uniform2752.Reader.FocusedOwner (E focus)
open _root_.Uniform2752.Reader.PM (Zeros Nonces packets)
open _root_.Uniform2752.Reader.Prep.Measure.Owner (first reads on_row at_iff)
open _root_.Uniform2754.Calls.Wire (Ring widen)
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ringQuery ring_low)
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical (packed isQuarter ring_inj)
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
  (vectorAt LeafStable leafLabels ringRowAt joinPacket stepPort Snapshot)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 3500000

variable {D : Finset Query} {p : _root_.Uniform2752.Digest.Place}

theorem paidOwnerHash_on_focus (Y : D → Ans) {q : Query}
    (row : row2752 q = some (.leaf p)) (yes : E p q) :
    paidOwnerHash p Y q = _root_.Alias29.Contest.extend D ∅ Y q := by
  by_cases mem : q ∈ D
  · let j : (layoutDeep D).leaf.J p := ⟨⟨q,mem⟩,row⟩
    have block : (layoutDeep D).leaf.block p j = (⟨q,mem⟩ : D) := rfl
    have atQ : ((layoutDeep D).leaf.block p j).val = q := rfl
    unfold paidOwnerHash
    rw [← atQ, on_row]
    simp only [focus, atQ, if_pos yes, block, _root_.Alias29.Contest.extend, dif_pos mem] <;> rfl
  · have outside : ¬ (∃ j, ((layoutDeep D).leaf.block p j).val = q) := by
      rintro ⟨j,h⟩
      exact mem (h ▸ ((layoutDeep D).leaf.block p j).property)
    unfold paidOwnerHash _root_.Uniform2752.Reader.Prep.Measure.Owner.extend
    rw [dif_neg outside]
    simp [_root_.Alias29.Contest.extend, mem]

structure PaidOwnerWords (p : _root_.Uniform2752.Digest.Place) (Z : Zeros p)
    (H G : Hash) : Prop where
  publicWord : ∀ q, _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.publicAt p q → G q = H q
  low : ∀ r : Ring, r.p = widen (packed p) → (r.row = 0 ∨ r.degree.val < 7) →
    G (ringQuery r) = H (ringQuery r)
  quarter : ∀ j : Nonces p, G (ringQuery (packets p (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.canonical p) j)) =
    H (ringQuery (packets p Z j))

variable {Z : Zeros p} {H G : Hash}

theorem paidOwnerWords_of_extension (Y : D → Ans)
    (publicWord : ∀ q, _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.publicAt p q → _root_.Alias29.Contest.extend D ∅ Y q = H q)
    (low : ∀ r : Ring, r.p = widen (packed p) → (r.row = 0 ∨ r.degree.val < 7) →
      _root_.Alias29.Contest.extend D ∅ Y (ringQuery r) = H (ringQuery r))
    (quarter : ∀ j : Nonces p, _root_.Alias29.Contest.extend D ∅ Y
      (ringQuery (packets p (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.canonical p) j)) = H (ringQuery (packets p Z j))) :
    PaidOwnerWords p Z H (paidOwnerHash p Y) := by
  constructor
  · intro q atQ
    have keep : E p q := by
      left
      rintro ⟨r,_,eq⟩
      have byte := atQ.1.2.1
      rw [← eq] at byte
      simp only [ringQuery, BitVec.toNat_ofNat, Nat.mod_eq_of_lt r.bound, ring_low] at byte
      omega
    exact (paidOwnerHash_on_focus Y atQ.2 keep).trans (publicWord q atQ)
  · intro r pos small
    have keep : E p (ringQuery r) := by
      left
      rintro ⟨s,yes,eq⟩
      have same := ring_inj eq
      subst s
      rcases small with row | degree
      · have eqRow := congrArg Fin.val row
        have one := yes.2.1
        omega
      · exact degree.ne yes.2.2
    exact (paidOwnerHash_on_focus Y (ringRowAt r pos) keep).trans (low r pos small)
  · intro j
    have keep : E p (ringQuery (packets p (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.canonical p) j)) := .inr ⟨j,rfl⟩
    exact (paidOwnerHash_on_focus Y (ringRowAt _ rfl) keep).trans (quarter j)

namespace PaidOwnerWords
variable (words : PaidOwnerWords p Z H G)

include words in
theorem vector : vectorAt p (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.canonical p) G = vectorAt p Z H := by
  have same : LeafStable p (fun r => G (ringQuery r)) (fun r => H (ringQuery r)) := words.low
  have tuple := funext words.quarter
  rw [vectorAt,vectorAt,leafLabels same,tuple]

include words in
theorem allowed {b : Snapshot p} {q : Query}
    (seen : _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.allowed (vectorAt p Z H) b q) : _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.focused p Z H q = G q := by
  have low (r : Ring) (pos : r.p = widen (packed p)) (small : r.row = 0 ∨ r.degree.val < 7) :
      _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.focused p Z H (ringQuery r) = G (ringQuery r) :=
    (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.focusedSame Z H (.inr ⟨r,pos,small,rfl⟩)).trans (words.low r pos small).symm
  rcases seen with atQ | ⟨o,t,i,k,_,rfl⟩
  · exact (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.focusedSame Z H (.inl atQ)).trans (words.publicWord q atQ).symm
  · unfold _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.dependency
    split
    · cases k with
      | none => exact low _ rfl (.inl rfl)
      | some j =>
          apply low _ rfl (.inr ?_)
          change 6-j.val < 7
          omega
    · cases k with
      | none => exact (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.focusedQuarter Z H _).trans (words.quarter _).symm
      | some j =>
          apply low _ rfl (.inr ?_)
          change 6-j.val < 7
          omega

end PaidOwnerWords

theorem paidOwnerExit_of_observed (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D)
    (input : ShrincsGolf.Input legacy2752.sizes .sign) (Y : D → Ans)
    {upper : Prop} {snapshot : Snapshot p}
    (words : PaidOwnerWords p Z H (paidOwnerHash p Y))
    (observed : _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.observed p Z H
      (focusedEntry input p ((Uo₀ hb (paidBase hb input)).t p Y).2) upper = some snapshot) :
    ownerExitAt hb (paidBase hb input) p Y := by
  let b := focusedEntry input p ((Uo₀ hb (paidBase hb input)).t p Y).2
  unfold _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.observed at observed
  obtain ⟨i,check,eq⟩ := _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.checkedSome observed
  have valid := check.2.2.2
  rw [eq] at valid
  have same : ∀ j ≤ i, ∀ q ∈ reads (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.focused p Z H) b j,
      _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.focused p Z H q = paidOwnerHash p Y q :=
    fun j hj q mem => words.allowed (valid j hj q mem)
  change first _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.zeroExit (paidOwnerHash p Y) b
  exact ⟨i,(at_iff _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.zeroExit same).mp check.1⟩

#print axioms paidOwnerHash_on_focus
#print axioms paidOwnerWords_of_extension
#print axioms PaidOwnerWords.vector
#print axioms PaidOwnerWords.allowed
#print axioms paidOwnerExit_of_observed
end
end Uniform2752.Reader.PaidCylinder
