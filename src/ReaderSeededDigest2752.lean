import ReaderSeededOpening2752
import ReaderSeededPaidCoordinates2752
import ReaderSharedCatalog2752
import ReaderDecoderProjection2752

/-! The true signing digest on the shared accepted rows. -/
namespace Uniform2752.Reader.ConcreteKernel.InstalledPosterior

open ShrincsGolf
open _root_.Alias29.Contest (extend)
open _root_.Alias29.U2752 (SignerLog legacy2752 images2752)
open _root_.Alias29.U2752.Signer.TopTokens (mark)
open _root_.Uniform2752.Digest (pick)
open _root_.Uniform2752.Digest.Payment (held)
open _root_.Uniform2752.Reader.DecoderProjection (pairCarry decoder_pick)
open Short2755.Primary.RootGame.Alias29.External (config)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg opening)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (Tp)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (bank domain messages)
open _root_.Alias29.U2754.Images (Bank)
open scoped Classical

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 26000
set_option synthInstance.maxHeartbeats 220000
attribute [local irreducible] Bank.book

variable (a : Adversary SignerLog.sub.sizes) (Q : ℕ) (input : Input legacy2752.sizes .sign)
    (b₀ : (seededTags a Q input).B)
    (desks : (seededTags a Q input).B → Uniform2754.Compiler.Tape.ReaderService.Desk images2752.sizes)

theorem seeded_copy_selected_tag (t : SeededMember a Q input) (s : Tp (Q - 6)) :
    (seededCopies a Q input b₀ desks (t,s)).tag = seededPaidTag a Q input t := by
  change seededLabel a Q input b₀ (movedRow a Q input t) = seededPaidTag a Q input t
  simp only [seededLabel, seededPaidTag_spec, Option.getD_some]

include b₀ desks in
theorem seeded_shared_digest
    (d : DirectData (SeededMember a Q input)) (f : OwnerInputs (SeededMember a Q input))
    (t : SeededMember a Q input) :
    letI := seededMemberTab a Q input
    let d' := sharedData input d f (bank a Q) Q (seededPaidTag a Q input) (seededPaidMask a Q input)
    let r := directRows d' (bank a Q) t
    r.signing.digest r.menu (ordinaryHash t) = (obsHead a Q input (movedRow a Q input t)).2 := by
  intro _ d' r
  letI := seededMemberTab a Q input
  let e := movedRow a Q input t
  let b := seededPaidTag a Q input t
  let key := tagData a Q input b
  let i : SeededMember a Q input × Tp (Q - 6) := (t,fun _ => 0)
  have picked : proposal a Q input e = some b := seededPaidTag_spec a Q input t
  obtain ⟨raw,_,table,_,_,_⟩ := (proposal_eq_some_iff a Q input e b).mp picked
  have pair := (member_key d' (bank a Q) Q (seededCopies a Q input b₀ desks)
    (seededRecord a Q input) (seededCopies_originalAlignment a Q input b₀ desks) i).1
  rw [seeded_copy_selected_tag a Q input b₀ desks t (fun _ => 0)] at pair
  change (seededRecord a Q input b).pair = r.signing.pair at pair
  have carry : normalizedCarry a Q key.raw key.target = pairCarry r.signing.pair :=
    (show normalizedCarry a Q key.raw key.target = pairCarry (seededRecord a Q input b).pair from rfl).trans
      (congrArg pairCarry pair)
  have accept : r.signing.accepted = seededPaidMask a Q input b :=
    shared_accepted input d f (bank a Q) Q (seededPaidTag a Q input) (seededPaidMask a Q input) t
  have decoder : targetDecoder a Q input e.2.1.1 (rowShifted a Q input e) =
      targetDecoder a Q input key.raw key.target := by
    calc
      _ = targetDecoder a Q input e.2.1.1 (rowSpliced a Q input e) :=
        (targetDecoder_splice a Q input e.2.1.1 (rowShifted a Q input e)
          (rowValue a Q input e).2.2.2.1).symm
      _ = _ := by rw [raw,table]
  have usableAt := tagData_live a Q input b
  funext l
  have word : observedWords a Q e.2.2.1 l = ordinaryHash t (msg l.1 l.2) := by
    rw [ordinaryHash, extend, dif_pos (messages a Q l.1 l.2)] <;> rfl
  change ((pick (mark r.signing.pair) (ordinaryHash t (msg l.1 l.2))).bind fun p =>
      if held r.signing.accepted p then some (ordinaryHash t (msg l.1 l.2)).toFin else none) =
    targetDecoder a Q input e.2.1.1 (rowShifted a Q input e) (observedWords a Q e.2.2.1 l)
  rw [decoder,word]
  unfold targetDecoder
  rw [carry, decoder_pick _ usableAt, accept] <;> rfl

theorem seeded_shared_lookup
    (d : DirectData (SeededMember a Q input)) (f : OwnerInputs (SeededMember a Q input))
    (menu : Menu Supplier.Var) (t : SeededMember a Q input) (s : Tp (Q - 6)) :
    letI := seededMemberTab a Q input
    let base := seededPinnedData a Q input desks b₀ d menu
    let data := sharedData input base (pinnedReads f) (bank a Q) Q (seededPaidTag a Q input)
      (seededPaidMask a Q input)
    let r := directRows data (bank a Q) t
    let x := seededCopies a Q input b₀ desks (t,s)
    opening (config r.signing.game) (starts r.signing.salt)
      (r.signing.digest r.menu (ordinaryHash t)) = (paidCopy data (bank a Q) Q x).lookup := by
  intro _ base data r x
  letI := seededMemberTab a Q input
  have digest : r.signing.digest r.menu (ordinaryHash t) = x.head.2 :=
    seeded_shared_digest a Q input b₀ desks base (pinnedReads f) t
  obtain ⟨_,_,startsEq,gameEq⟩ := seeded_ordered_fields a Q input desks b₀ d f menu t
  have salt : starts r.signing.salt = x.head.1 := startsEq
  have game : r.signing.game = x.game := gameEq
  change opening (config r.signing.game) (starts r.signing.salt)
      (r.signing.digest r.menu (ordinaryHash t)) = opening (config x.game) x.head.1 x.head.2
  rw [digest,salt,game]

#print axioms seeded_copy_selected_tag
#print axioms seeded_shared_digest
#print axioms seeded_shared_lookup
end
end Uniform2752.Reader.ConcreteKernel.InstalledPosterior
