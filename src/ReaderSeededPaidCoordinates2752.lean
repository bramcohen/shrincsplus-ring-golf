import ReaderSeededPopulation2752
import ReaderJointOwnerReads2752
import ReaderPaidTestsAtDraw2752

/-! Instantiate both paid draw tests on the seed-refined members. See ReaderJointCarrier2752. -/
namespace Uniform2752.Reader.ConcreteKernel.InstalledPosterior
open ShrincsGolf Uniform2754.Compiler
open _root_.Alias29.Contest (extend)
open _root_.Alias29.U2752 (legacy2752 images2752)
open _root_.Alias29.U2754.Images (request)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling (installationSeed)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Isolated
  (focusedEntry focusedEntry_local focusedEntry_spec)
open _root_.Uniform2752.Reader.ConcretePopulation.ConcretePopulationSpec (installedPinnedRoom)
open _root_.Uniform2752.CountScreen (newCT)
open _root_.Uniform2752.Reuse.Mask.LogRows (decisions)
open _root_.Uniform2752.Reader.PaidCylinder
  (CanonicalUpperTable PaidOwnerWords paidBase paidOwnerHash paidOwnerWords_of_extension
   upperRepresentative)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (Tp)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
  (Menu ordinaryZeros trialSites)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.Supplier (Var)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (bank domain sites)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.ReturnChoice.Source
  (RingBackground)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
  (DirectData OwnerInputs PaidDrawCoordinates SharedTestsAtDraw jointOwnerStartAt
   PointOwner Room directRows jointOwnerStartAt_of_lt offerCarry offerInputs orderedData
   pinnedReads room_iff_of_columns sharedData sharedTests_of_paidCoordinates)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.BankHistory (acceptedAt)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid (Half)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 4300000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000

variable (a : Adversary _root_.Alias29.U2752.SignerLog.sub.sizes) (Q : ℕ) (input : Input legacy2752.sizes .sign)
    (b₀ : (seededTags a Q input).B)

def seededPaidTag (t : SeededMember a Q input) : (seededTags a Q input).B :=
  (proposal a Q input (movedRow a Q input t)).getD b₀

theorem seededPaidTag_selected (t : SeededMember a Q input) :
    proposal a Q input (movedRow a Q input t) = some (seededPaidTag a Q input b₀ t) := by
  obtain ⟨b, chosen⟩ := movedRow_proposal a Q input t
  simp [seededPaidTag, chosen]

def seededPaidAccepted (b : (seededTags a Q input).B) :=
  acceptedAt (decisions (bank a Q) (paidBase (bank a Q) input) (tagData a Q input b).target)

def seededPaidTable (t : SeededMember a Q input) : Tables (domain a Q) :=
  (tagData a Q input (seededPaidTag a Q input b₀ t)).target

variable
  (desks : (seededTags a Q input).B → Uniform2754.Compiler.Tape.ReaderService.Desk images2752.sizes)
  (d : DirectData (SeededMember a Q input)) (f : OwnerInputs (SeededMember a Q input))
  (menu : Menu Var)

theorem seededPaidCoordinates :
    letI := seededMemberTab a Q input
    PaidDrawCoordinates input (seededPinnedData a Q input desks b₀ d menu) f (bank a Q) Q
      (seededPaidTag a Q input b₀) (seededPaidAccepted a Q input) (seededPaidTable a Q input b₀) := by
  letI := seededMemberTab a Q input
  let Y := seededPaidTable a Q input b₀
  let S := fun t : SeededMember a Q input => (rowValue a Q input (movedRow a Q input t)).1
  let dummy := fun t : SeededMember a Q input => (rowValue a Q input (movedRow a Q input t)).2.2.2.1
  have target (t : SeededMember a Q input) :
      Y t = spliceMsg (normalizedShift a Q t.val.2.1.1 (S t) (MemberTab.tab t)) (dummy t) := by
    obtain ⟨raw, seed, table⟩ := movedRow_selected_coordinates a Q input t
      (seededPaidTag a Q input b₀ t) (seededPaidTag_selected a Q input b₀ t)
    simpa only [raw, seed] using table
  refine ⟨fun _ => rfl, ?_, ?_, focusedEntry_local input, ?_, ?_⟩
  · intro t x bg
    let H := extend (domain a Q) ∅ (MemberTab.tab t)
    change RingBackground t.val.2.1.1 H x at bg
    change CanonicalUpperTable (bank a Q) t.val.2.1.1 H x (Y t)
    rw [target t]
    exact ⟨normalizedSpliced_top_word a Q t.val.2.1.1 (MemberTab.tab t) (S t) (dummy t),
      normalizedSpliced_lower_word a Q t.val.2.1.1 (MemberTab.tab t) (S t) (dummy t) x.p,
      normalizedSpliced_top_block a Q t.val.2.1.1 (MemberTab.tab t) (S t) (dummy t) x.h bg.2.2.2,
      fun l => normalizedSpliced_lower_block a Q t.val.2.1.1 (MemberTab.tab t) (S t) (dummy t)
        x.h bg.2.2.2 (upperRepresentative x.p l) l⟩
  · intro t p
    let H := extend (domain a Q) ∅ (MemberTab.tab t)
    change PaidOwnerWords p (ordinaryZeros (S t) H p) H (paidOwnerHash p (Y t))
    rw [target t]
    exact paidOwnerWords_of_extension _
      (normalizedSpliced_public_word a Q t.val.2.1.1 (MemberTab.tab t) (S t) (dummy t))
      (normalizedSpliced_low_word a Q t.val.2.1.1 (MemberTab.tab t) (S t) (dummy t))
      (normalizedSpliced_quarter_word a Q t.val.2.1.1 (MemberTab.tab t) (S t) (dummy t) p)
  · intro p c
    obtain ⟨_, _, _, _, _, _, _, high, _, _⟩ := focusedEntry_spec input p c
    exact high
  · intro t p c carry
    change jointOwnerStartAt input p (offerCarry t p) = focusedEntry input p c
    have bound : (offerCarry t p).val < newCT 0 := carry.symm ▸ c.isLt
    exact (jointOwnerStartAt_of_lt input p (offerCarry t p) bound).trans
      (congrArg (focusedEntry input p) (Fin.ext carry))

theorem seededSharedTests
    (sites : ∀ sk b, request (installationSeed sk) b ∈ domain a Q)
    (back : LocalPool (Rows (seededTags a Q input) a (domain a Q)
      (Tp (min 4 (Q - 2)) × Fin (decoded a Q input).N)) (domain a Q) (Q-6) →
      Half → Half → Tables (domain a Q))
    (inside : trialSites a Q ⊆ domain a Q) :
    letI := seededMemberTab a Q input
    SharedTestsAtDraw input (seededPinnedData a Q input desks b₀ d menu) f (bank a Q) Q
      (seededPaidTag a Q input b₀) (seededPaidAccepted a Q input) sites back inside := by
  letI := seededMemberTab a Q input
  exact sharedTests_of_paidCoordinates input (seededPinnedData a Q input desks b₀ d menu) f
    (bank a Q) Q (seededPaidTag a Q input b₀) (seededPaidAccepted a Q input)
    (seededPaidTable a Q input b₀) (seededPaidCoordinates a Q input b₀ desks d f menu)
    sites back inside

theorem seededSharedRoom (point : PointOwner) :
    letI := seededMemberTab a Q input
    Room (directRows (sharedData input (seededPinnedData a Q input desks b₀ d menu) (pinnedReads f)
      (bank a Q) Q (seededPaidTag a Q input b₀) (seededPaidAccepted a Q input)) (bank a Q))
      Q (sites a Q) := by
  letI := seededMemberTab a Q input
  let data := seededPinnedData a Q input desks b₀ d menu
  let owners := pinnedReads f
  let shared := sharedData input data owners (bank a Q) Q
    (seededPaidTag a Q input b₀) (seededPaidAccepted a Q input)
  let ordered := orderedData data (offerInputs input owners)
  have sameRoom := room_iff_of_columns Q (sites a Q)
    (directRows shared (bank a Q)) (directRows ordered (bank a Q))
    (fun _ _ _ => by
      funext q
      rfl)
    (fun _ _ _ => by
      funext q
      rfl)
  exact sameRoom.mpr ((installedPinnedRoom (a := a) (Q := Q) (input := input)
    (sel := seededSelector a Q input) point menu (seededPosteriorData a Q input desks b₀ d) owners).1)

#print axioms seededSharedRoom
#print axioms seededPaidTag
#print axioms seededPaidTag_selected
#print axioms seededPaidAccepted
#print axioms seededPaidTable
#print axioms seededPaidCoordinates
#print axioms seededSharedTests
end
end Uniform2752.Reader.ConcreteKernel.InstalledPosterior
