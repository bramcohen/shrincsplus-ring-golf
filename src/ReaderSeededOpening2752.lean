import ReaderSeededGridFamily2752
import ReaderGridSourceWalk2752
import Uniform2752NonceTagProjection
import Uniform2752NonceWinnerSpec

/-! See ReaderSeededOpening2752.md. -/
namespace Uniform2752.Reader.ConcreteKernel.InstalledPosterior
open ShrincsGolf
open _root_.Alias29.U2752 (legacy2752 images2752)
open _root_.Uniform2752.Reader.PM (quarter_book)
open Uniform2754.Compiler.Tape
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (Tp)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (domain bank sites)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.CappedWriter (programs)
open scoped Classical

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 220000
attribute [local irreducible] _root_.Alias29.U2754.Images.Bank.book

variable (a : Adversary _root_.Alias29.U2752.SignerLog.sub.sizes) (Q : ℕ) (input : Input legacy2752.sizes .sign)
    (b₀ : (seededTags a Q input).B)
    (desks : (seededTags a Q input).B → ReaderService.Desk images2752.sizes)

theorem seeded_gameAt_desk
    (desks' : (seededTags a Q input).B → ReaderService.Desk images2752.sizes)
    (b : (seededTags a Q input).B) :
    seededGameAt a Q input b₀ desks b = seededGameAt a Q input b₀ desks' b := rfl

theorem seeded_game_desk
    (desks' : (seededTags a Q input).B → ReaderService.Desk images2752.sizes)
    (e : SeededRows a Q input) :
    seededGame a Q input desks b₀ e = seededGame a Q input desks' b₀ e := rfl

variable (d : DirectData (SeededMember a Q input)) (f : OwnerInputs (SeededMember a Q input))
    (menu : Menu Supplier.Var)

def seededWinnerData : DirectData (SeededMember a Q input) :=
  letI := seededMemberTab a Q input
  winnerOrdered input (seededOrderedData a Q input desks b₀ d f menu) (pinnedReads f) (bank a Q) Q

theorem seededWinner_data (point : PointOwner) (complete : _root_.Alias29.U2752.SignerLog.sub.Completeness) :
    let S := seededPopulation a Q input desks b₀ d f menu point complete
    (S.winnerSpec (pinnedReads f) (seeded_population_ordered a Q input desks b₀ d f menu point complete)).d =
      seededWinnerData a Q input b₀ desks d f menu := rfl

theorem seededCopies_observed :
    letI := seededMemberTab a Q input
    ObservedRow (seededWinnerData a Q input b₀ desks d f menu) Q (seededCopies a Q input b₀ desks) := by
  intro inst i
  letI := seededMemberTab a Q input
  obtain ⟨_,_,hs,hg⟩ := seeded_ordered_fields a Q input desks b₀ d f menu i.1
  exact ⟨hg,hs⟩

theorem seededCopies_originalAlignment :
    letI := seededMemberTab a Q input
    MemberAlignment Q (seededCopies a Q input b₀ desks) (seededRecord a Q input) := by
  intro inst i
  letI := seededMemberTab a Q input
  have eq := seededCopies_alignment a Q input b₀ desks i
  let b := (seededCopies a Q input b₀ desks i).tag
  have clean := TagRecord.unshift_clean (quarter_book (bank a Q)) (tagData a Q input b).seed
    (seededRecord a Q input b)
  exact ⟨eq.1,clean.symm.trans eq.2.1,eq.2.2⟩

theorem seededCopies_opening :
    letI := seededMemberTab a Q input
    VisibleOpening (seededWinnerData a Q input b₀ desks d f menu) (bank a Q) Q
      (seededCopies a Q input b₀ desks) (tagLeaf (seededRecord a Q input) desks) := by
  intro inst
  letI := seededMemberTab a Q input
  exact tag_opening _ _ _ _ _ _
    (seededCopies_originalAlignment a Q input b₀ desks) (seededCopies_observed a Q input b₀ desks d f menu)

def seededPaidPrefix (i : SeededMember a Q input × Tp (Q - 6)) : Tp (min 4 (Q - 2)) :=
  i.1.val.2.2.2.2.1

theorem seeded_tag_projection
    (need : SeededMember a Q input × Tp (Q - 6) → Prop)
    (r : (seededTags a Q input).B × ReaderLeaf.DeskKey → Fin 14)
    (cost : SeededMember a Q input × Tp (Q - 6) → ℚ) :
    letI := seededMemberTab a Q input
    let W := seededWinnerData a Q input b₀ desks d f menu
    let P := paidGridTemplate (Q := Q) W (bank a Q) (sites a Q)
    let xs := seededCopies a Q input b₀ desks
    let leaf := tagLeaf (seededRecord a Q input) desks
    let pre := seededPaidPrefix a Q input
    (∀ i, (paidCopy W (bank a Q) Q (xs i)).Matches (leaf (xs i).tag).desk) →
    ReaderLeaf.rowTest programs a (Q - 2) leaf (fun i => (xs i).tag) (fun i => (xs i).game)
      (paidAtom Q xs pre) need r cost →
    TagProjectionResult W (bank a Q) Q xs (seededRecord a Q input) desks pre need r cost := by
  intro inst W P xs leaf pre agree ok
  letI := seededMemberTab a Q input
  exact installed_tag_projection W (bank a Q) Q xs (seededRecord a Q input) desks pre need r cost
    (seededCopies_originalAlignment a Q input b₀ desks)
    (seededCopies_observed a Q input b₀ desks d f menu) (seeded_index_nonempty a Q input P) agree ok

#print axioms seeded_gameAt_desk
#print axioms seeded_game_desk
#print axioms seededWinner_data
#print axioms seededCopies_observed
#print axioms seededCopies_originalAlignment
#print axioms seededCopies_opening
#print axioms seeded_tag_projection
end
end Uniform2752.Reader.ConcreteKernel.InstalledPosterior
