import ReaderSeededDigest2752
import ReaderSeededReceiptComparison2752
import ReaderUpperDeskWords2752
import Uniform2752NonceDeskForced
import Uniform2752NonceVisibleBackground

/-! The installed signing, padding and frame comparisons for the common desk. -/
namespace Uniform2752.Reader.ConcreteKernel.InstalledPosterior

open ShrincsGolf
open _root_.Alias29.U2752 (legacy2752 images2752)
open _root_.Alias29.U2754.Images (RawTable)
open Short2755.Primary.RootGame.Alias29.External (config)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins frame frame_eq frame_msg msg opening)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Uniform2754.Compiler.Tape
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (Tp)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (bank domain)
open ReaderService ReaderService.VisibleDesk
open Uniform2754.Compiler.Channel Uniform2754.Compiler.Channel.Live
open scoped Classical

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 26000
set_option synthInstance.maxHeartbeats 220000
attribute [local irreducible] _root_.Alias29.U2754.Images.Bank.book

variable (a : Adversary _root_.Alias29.U2752.SignerLog.sub.sizes) (Q : ℕ) (input : Input legacy2752.sizes .sign)
    (b₀ : (seededTags a Q input).B)
    (desks : (seededTags a Q input).B → Desk images2752.sizes)
    (d : DirectData (SeededMember a Q input)) (f : OwnerInputs (SeededMember a Q input))
    (menu : Menu Supplier.Var)

local notation "base" => seededPinnedData a Q input desks b₀ d menu
local notation "tags" => seededPaidTag a Q input b₀
local notation "mask" => seededPaidAccepted a Q input
local notation "data" => sharedData input base (pinnedReads f) (bank a Q) Q tags mask
local notation "family" => seededCopies a Q input b₀ desks
local notation "copies" => fun i => paidCopy data (bank a Q) Q (family i)
local notation "select" => fun b => (seededRecord a Q input b).selector

theorem seeded_shared_payload (i : SeededMember a Q input × Tp (Q - 6))
    (es : Uniform2754.Compiler.History images2752.sizes) (m : Message) :
    letI := seededMemberTab a Q input
    let c := copies i
    c.payload es m = (c.lookup m).bind
      (fun k => (sharedCatalog input base (pinnedReads f) (bank a Q) Q tags c.tag k).bind
        (fun row => row.pack k)) := by
  intro inst c
  letI := seededMemberTab a Q input
  let r := directRows data (bank a Q) i.1
  have payload := ordinaryReply data (bank a Q) Q (family i) es m
  have lookup := congrFun (seeded_shared_lookup a Q input b₀ desks d f menu i.1 i.2) m
  change c.payload es m =
    (opening (config r.signing.game) (starts r.signing.salt) (r.signing.digest r.menu (ordinaryHash i.1)) m).bind
      (fun k => (sharedCatalog input base (pinnedReads f) (bank a Q) Q tags (tags i.1) k).bind
        (fun row => row.pack k)) at payload
  have label : c.tag = tags i.1 := seeded_copy_selected_tag a Q input b₀ desks i.1 i.2
  rw [lookup, ← label] at payload
  exact payload

theorem seeded_shared_signs :
    letI := seededMemberTab a Q input
    ∀ b E m l, UniqueAt (SignAt copies b E m l) := by
  intro inst b E m l
  letI := seededMemberTab a Q input
  apply (unique_iff _ none).mpr
  refine ⟨l.bind (fun k => (sharedCatalog input base (pinnedReads f) (bank a Q) Q tags b k).bind
    (fun row => row.pack k)),?_⟩
  rintro y ⟨i,es,_,tag,_,lookup,rfl⟩
  rw [seeded_shared_payload a Q input b₀ desks d f menu i es m, tag, lookup]

theorem seeded_shared_desk_tests :
    letI := seededMemberTab a Q input
    (∀ b E q, EditedOrGatedHeader q → Compatible (WordAt copies b E q)) →
    Tests copies select := by
  intro inst headers
  letI := seededMemberTab a Q input
  refine ⟨seeded_shared_signs a Q input b₀ desks d f menu,
    paidWords_of_headers data (bank a Q) (seededCopies_originalAlignment a Q input b₀ desks) headers,
    paidPads data (bank a Q) Q family (seededCopies_padding a Q input b₀ desks),?_⟩
  intro i es q l _ fr
  obtain ⟨salt,m⟩ := l
  have eq := frame_eq.mp fr
  subst q
  rw [ordinaryLow _ _ _ _ _ _ (.inr (msg_low m salt))]
  exact seededCopies_frames a Q input b₀ desks i (salt,m)

theorem seeded_shared_desk
    (bids : (seededTags a Q input).B → List (Entry images2752.sizes) → Query → Bid) :
    letI := seededMemberTab a Q input
    (∀ b E q, EditedOrGatedHeader q → Compatible (WordAt copies b E q)) →
    Realizable copies select bids := by
  intro inst headers
  letI := seededMemberTab a Q input
  exact sufficient copies select bids (seeded_shared_desk_tests a Q input b₀ desks d f menu headers)

theorem seeded_shared_upper_options {policy : RawTable → Coins → Uniform2754.Compiler.History images2752.sizes → Query → Bool}
    (factor : ∀ t : SeededMember a Q input, d.release t =
      policy t.val.2.1.1 (coinAt (seededTags a Q input) a (domain a Q)
        (Tp (min 4 (Q - 2)) × Fin (decoded a Q input).N) t.val))
    (b : (seededTags a Q input).B) (E : List (Entry images2752.sizes))
    (q : Query) (low : q.2.toNat % 256 = 0 ∨ q.2.toNat % 256 = 4) :
    letI := seededMemberTab a Q input
    UniqueAt (OptionalWordAt copies b E q) := by
  intro inst
  letI := seededMemberTab a Q input
  have tagEq {i j : SeededMember a Q input × Tp (Q - 6)}
      (same : (family i).tag = (family j).tag) : tags i.1 = tags j.1 :=
    (seeded_copy_selected_tag a Q input b₀ desks i.1 i.2).symm.trans
      (same.trans (seeded_copy_selected_tag a Q input b₀ desks j.1 j.2))
  have agree {i j : SeededMember a Q input × Tp (Q - 6)}
      (same : (family i).tag = (family j).tag) :=
    seededPaidTag_same_words a Q input b₀ i.1 j.1 (tagEq same)
  refine ordinary_options_upper data (bank a Q) family ?_ ?_ ?_ b E q low
  · intro i j same
    exact (agree same).1
  · intro i j same query header
    have off : query ∉ msgCoordinates := by
      intro mem
      unfold msgCoordinates at mem
      obtain ⟨l,_,eq⟩ := Finset.mem_image.mp mem
      rw [← eq, msg_low l.2 l.1] at header
      omega
    exact ((agree same).2.2 query off).symm
  · intro i j same
    have left := (seededCopies_originalAlignment a Q input b₀ desks i).2.2
    have right := (seededCopies_originalAlignment a Q input b₀ desks j).2.2
    rw [same] at left
    have coin := left.symm.trans right
    change d.release i.1 = d.release j.1
    rw [factor i.1, factor j.1, (agree same).1, coin]

theorem seeded_shared_upper_words {policy : RawTable → Coins → Uniform2754.Compiler.History images2752.sizes → Query → Bool}
    (factor : ∀ t : SeededMember a Q input, d.release t =
      policy t.val.2.1.1 (coinAt (seededTags a Q input) a (domain a Q)
        (Tp (min 4 (Q - 2)) × Fin (decoded a Q input).N) t.val))
    (b : (seededTags a Q input).B) (E : List (Entry images2752.sizes))
    (q : Query) (low : q.2.toNat % 256 = 0 ∨ q.2.toNat % 256 = 4) :
    letI := seededMemberTab a Q input
    Compatible (WordAt copies b E q) := by
  intro inst
  letI := seededMemberTab a Q input
  apply words_of_optional
  exact seeded_shared_upper_options a Q input b₀ desks d f menu factor b E q low

#print axioms seeded_shared_upper_options

theorem seeded_shared_byte_three_words
    (b : (seededTags a Q input).B) (E : List (Entry images2752.sizes))
    (q : Query) (low : q.2.toNat % 256 = 3) :
    letI := seededMemberTab a Q input
    Compatible (WordAt copies b E q) := by
  intro inst
  letI := seededMemberTab a Q input
  apply words_of_optional
  rintro left right ⟨fr,_,i,es,_,ti,_,rfl⟩ ⟨_,_,j,fs,_,tj,_,rfl⟩
  have same : tags i.1 = tags j.1 :=
    (seeded_copy_selected_tag a Q input b₀ desks i.1 i.2).symm.trans
      (ti.trans (tj.symm.trans (seeded_copy_selected_tag a Q input b₀ desks j.1 j.2)))
  have off : q ∉ msgCoordinates := by
    intro mem
    unfold msgCoordinates at mem
    obtain ⟨l,_,eq⟩ := Finset.mem_image.mp mem
    rw [← eq,frame_msg] at fr
    cases fr
  have word := (seededPaidTag_same_words a Q input b₀ i.1 j.1 same).2.2 q off
  rw [ordinaryRule_of_ungated data (bank a Q) (family i) es q (by omega) (by omega) (by omega),
    ordinaryRule_of_ungated data (bank a Q) (family j) fs q (by omega) (by omega) (by omega)]
  exact congrArg some word.symm

theorem seeded_shared_desk_of_ring_words
    {policy : RawTable → Coins → Uniform2754.Compiler.History images2752.sizes → Query → Bool}
    (factor : ∀ t : SeededMember a Q input, d.release t =
      policy t.val.2.1.1 (coinAt (seededTags a Q input) a (domain a Q)
        (Tp (min 4 (Q - 2)) × Fin (decoded a Q input).N) t.val))
    (bids : (seededTags a Q input).B → List (Entry images2752.sizes) → Query → Bid) :
    letI := seededMemberTab a Q input
    (∀ b E q, q.2.toNat % 256 = 231 → Compatible (WordAt copies b E q)) →
    Realizable copies select bids := by
  intro inst rings
  letI := seededMemberTab a Q input
  apply seeded_shared_desk a Q input b₀ desks d f menu bids
  intro b E q header
  rcases header with zero | three | four | ring
  · exact seeded_shared_upper_words a Q input b₀ desks d f menu factor b E q (.inl zero)
  · exact seeded_shared_byte_three_words a Q input b₀ desks d f menu b E q three
  · exact seeded_shared_upper_words a Q input b₀ desks d f menu factor b E q (.inr four)
  · exact rings b E q ring

#print axioms seeded_shared_byte_three_words
#print axioms seeded_shared_desk_of_ring_words
#print axioms seeded_shared_upper_words
#print axioms seeded_shared_payload
#print axioms seeded_shared_signs
#print axioms seeded_shared_desk_tests
#print axioms seeded_shared_desk
end
end Uniform2752.Reader.ConcreteKernel.InstalledPosterior
