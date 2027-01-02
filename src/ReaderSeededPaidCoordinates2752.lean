import ReaderJointOwnerReads2752
import ReaderSeededPopulation2752
import ReaderPaidTestsAtDraw2752

/-! The normalized seeded table supplies the paid draw tests. -/
namespace Uniform2752.Reader.ConcreteKernel.InstalledPosterior
open ShrincsGolf
open _root_.Alias29.Contest (extend)
open _root_.Alias29.Shortage (Ans)
open _root_.Alias29.U2752 (SignerLog legacy2752)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Isolated (focusedEntry focusedEntry_spec focusedEntry_local)
open _root_.Uniform2752.Digest (Place)
open _root_.Uniform2752.Reuse.Mask.LogRows (decisions)
open _root_.Uniform2752.Reader.PaidCylinder
  (paidBase upperRepresentative paidOwnerWords_of_extension)
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ringQuery)
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (bank domain)
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.BankHistory (acceptedAt)
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.DirectGate (Direct)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 4200000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000

variable (a : Adversary SignerLog.sub.sizes) (Q : ℕ) (input : Input legacy2752.sizes .sign)

def seededPaidTag (u : SeededMember a Q input) : (seededTags a Q input).B :=
  (movedRow_proposal a Q input u).choose

theorem seededPaidTag_spec (u : SeededMember a Q input) :
    proposal a Q input (movedRow a Q input u) = some (seededPaidTag a Q input u) :=
  (movedRow_proposal a Q input u).choose_spec

def seededPaidTable (u : SeededMember a Q input) : domain a Q → Ans :=
  (tagData a Q input (seededPaidTag a Q input u)).target

def seededPaidMask (b : (seededTags a Q input).B) : Place → Prop :=
  acceptedAt (decisions (bank a Q) (paidBase (bank a Q) input) (tagData a Q input b).target)

theorem seededPaidCoordinates
    (d : DirectData (SeededMember a Q input)) (f : OwnerInputs (SeededMember a Q input))
    (seed : ∀ t, (d.row t).seed = (rowValue a Q input (movedRow a Q input t)).1) :
    letI := seededMemberTab a Q input
    PaidDrawCoordinates input d f (bank a Q) Q (seededPaidTag a Q input)
      (seededPaidMask a Q input) (seededPaidTable a Q input) := by
  intro inst
  letI := seededMemberTab a Q input
  refine ⟨fun _ => rfl, ?_, ?_, focusedEntry_local input, ?_, ?_⟩
  · intro t x bg
    let b := seededPaidTag a Q input t
    let key := tagData a Q input b
    let h := MemberTab.tab t
    let dummy := (rowValue a Q input (movedRow a Q input t)).2.2.2.1
    obtain ⟨raw,_,canonical⟩ := movedRow_selected_coordinates a Q input t b
      (seededPaidTag_spec a Q input t)
    have agree : ∀ q, Direct q → x.h q = extend (domain a Q) ∅ h q := bg.2.2.2
    refine ⟨?_,?_,?_,?_⟩
    · intro i j
      change key.target _ = _
      rw [canonical, ← raw]
      exact normalizedSpliced_top_word a Q key.raw h key.seed dummy i j
    · intro l i j
      change key.target _ = _
      rw [canonical, ← raw]
      exact normalizedSpliced_lower_word a Q key.raw h key.seed dummy x.p l i j
    · intro j
      change key.target j.val = _
      rw [canonical]
      exact normalizedSpliced_top_block a Q key.raw h key.seed dummy x.h agree j
    · intro l j
      change key.target j.val = _
      rw [canonical]
      exact normalizedSpliced_lower_block a Q key.raw h key.seed dummy x.h agree
        (upperRepresentative x.p l) l j
  · intro t p
    let b := seededPaidTag a Q input t
    let key := tagData a Q input b
    let h := MemberTab.tab t
    let dummy := (rowValue a Q input (movedRow a Q input t)).2.2.2.1
    obtain ⟨_,selectedSeed,canonical⟩ := movedRow_selected_coordinates a Q input t b
      (seededPaidTag_spec a Q input t)
    have seed_eq : (d.row t).seed = key.seed := (seed t).trans selectedSeed.symm
    apply paidOwnerWords_of_extension (seededPaidTable a Q input t)
    · intro q atQ
      change extend (domain a Q) ∅ key.target q = extend (domain a Q) ∅ h q
      rw [canonical]
      exact normalizedSpliced_public_word a Q key.raw h key.seed dummy q atQ
    · intro r pos small
      change extend (domain a Q) ∅ key.target _ = extend (domain a Q) ∅ h _
      rw [canonical]
      exact normalizedSpliced_low_word a Q key.raw h key.seed dummy r pos small
    · intro j
      change extend (domain a Q) ∅ key.target _ = extend (domain a Q) ∅ h
        (ringQuery (Uniform2752.Reader.PM.packets p
          (ordinaryZeros (d.row t).seed (extend (domain a Q) ∅ h) p) j))
      rw [canonical, seed_eq]
      exact normalizedSpliced_quarter_word a Q key.raw h key.seed dummy p j
  · intro p c
    obtain ⟨_,_,_,_,_,_,_,high,_,_⟩ := focusedEntry_spec input p c
    exact high
  · intro t p c value
    change jointOwnerStartAt input p (offerCarry t p) = focusedEntry input p c
    have bound : (offerCarry t p).val < Uniform2752.CountScreen.newCT 0 := value.symm ▸ c.isLt
    exact (jointOwnerStartAt_of_lt input p (offerCarry t p) bound).trans
      (congrArg (focusedEntry input p) (Fin.ext value))

#print axioms seededPaidTag_spec
#print axioms seededPaidCoordinates
end
end Uniform2752.Reader.ConcreteKernel.InstalledPosterior
