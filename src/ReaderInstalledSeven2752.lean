import ReaderLiveSevenBids2752
import SignLogOwnerComplete2752

/-! ReaderInstalledSeven2752.md. Supply the desk and capped completeness together. -/
namespace Uniform2752.Reader.ConcreteKernel.InstalledPosterior

open ShrincsGolf
open _root_.Alias29.U2752 (legacy2752 images2752 images2752_complete_capped)
open _root_.Alias29.U2754.Images (RawTable)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Uniform2754.Compiler.Tape
open Uniform2754.Compiler.Channel Uniform2754.Compiler.Channel.Live
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (bank sites trials)
open ReaderService
open scoped Classical

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 26000
set_option synthInstance.maxHeartbeats 240000

variable (a : Adversary _root_.Alias29.U2752.SignerLog.sub.sizes) (Q : ℕ) (input : Input legacy2752.sizes .sign)
    (d : DirectData (SeededMember a Q input)) (f : OwnerInputs (SeededMember a Q input))
    (menu : Menu Supplier.Var) (point : PointOwner)
    (policy : RawTable → Coins → Uniform2754.Compiler.History images2752.sizes → Query → Bool)

local notation "T" => seededTags a Q input
local notation "base" => withReleasePolicy a Q input d policy
local notation "complete" => images2752_complete_capped

def initialSevenDesk (b : T.B) : Desk images2752.sizes where
  back := 0
  selector := (seededRecord a Q input b).selector
  payload _ _ _ := none
  partialWord _ _ := none
  bid _ _ := silentBid 7

theorem installed_seven_reader (hQ : 6 ≤ Q) :
    ∃ (b₀ : T.B) (p : T.B → Desk images2752.sizes),
      let S := seededSharedPopulation a Q input p b₀ base f menu point complete
      letI := S.memberTab
      IssuedEvidence S.rows Q (sites a Q) S.back (trials a Q) ∧
      AtDraw S.rows Q (sites a Q) S.back (trials a Q) ∧
      deskMatchesGrid a Q input b₀ p base f menu point complete ∧
      sevenGridTest a Q input b₀ p base f menu point complete ∧
      liveProjectionResult a Q input b₀ p base f menu point complete := by
  obtain ⟨b₀⟩ := seeded_tag_nonempty a Q input
  obtain ⟨p,_,matched,test⟩ := installed_seven_grid a Q input b₀ d f menu point complete
    hQ policy (fun _ _ _ => silentBid 7) (initialSevenDesk a Q input)
  refine ⟨b₀,p,?_,?_,matched,test,?_⟩
  · exact seededSharedPopulation_issued a Q input p b₀ base f menu point complete
  · exact seededSharedAtDraw_of_tape a Q input p b₀ base f menu point complete
      (policy := policy) (fun _ => rfl)
  · exact exact_seven_result a Q input b₀ p base f menu point complete matched test

theorem installed_seven_from_rows (hQ : 6 ≤ Q) :
    ∃ (t : SeededMember a Q input) (menu : Menu Supplier.Var) (point : PointOwner),
      point.Fits (ordinaryHash t) menu ∧
    ∃ (b₀ : T.B) (p : T.B → Desk images2752.sizes),
      let S := seededSharedPopulation a Q input p b₀ base f menu point complete
      letI := S.memberTab
      IssuedEvidence S.rows Q (sites a Q) S.back (trials a Q) ∧
      AtDraw S.rows Q (sites a Q) S.back (trials a Q) ∧
      deskMatchesGrid a Q input b₀ p base f menu point complete ∧
      sevenGridTest a Q input b₀ p base f menu point complete ∧
      liveProjectionResult a Q input b₀ p base f menu point complete := by
  letI := seededMemberTab a Q input
  let P := paidGridTemplate (Q := Q) d (bank a Q) (sites a Q)
  obtain ⟨i⟩ := seeded_index_nonempty a Q input P
  let m := (compiled (orderedRows d f (bank a Q)) Q i.1).menu
  exact ⟨i.1,m,pointAt d f i.1,pointAt_fits d f (bank a Q) Q i.1,
    installed_seven_reader a Q input d f m (pointAt d f i.1) policy hQ⟩

#print axioms installed_seven_from_rows
#print axioms installed_seven_reader
end
end Uniform2752.Reader.ConcreteKernel.InstalledPosterior
