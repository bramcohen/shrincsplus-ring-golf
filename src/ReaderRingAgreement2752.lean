import ReaderRingFamily2752

/-! Cache and grant agreement for the four ring families.
See ReaderDeepDeskWords2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Calls.Wire (Ring)
open CappedWriter (size)
open Channel Channel.Live
open _root_.Uniform2752.Reader.ConcreteKernel (messageCoordinate_low msgCoordinates)
open scoped Classical

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 24000

theorem ring_word_agreement {h g : Hash} (words : ∀ p, p ∉ msgCoordinates → h p = g p)
    (r : Ring) : h (ringQuery r) = g (ringQuery r) := by
  apply words
  intro mem
  have low := messageCoordinate_low mem
  simp only [ringQuery, BitVec.toNat_ofNat, Nat.mod_eq_of_lt r.bound, ring_low] at low
  contradiction

theorem painted_middle_agreement {V : Type} (M : MData V) {h g : Hash}
    (words : ∀ p, p ∉ msgCoordinates → h p = g p) :
    middle h M = middle g M := by
  have paintEq : paint h M = paint g M := by
    funext r c
    unfold paint
    rw [ring_word_agreement words]
  unfold middle
  rw [paintEq]

namespace Menu
variable {V : Type} (d e : Menu V) (S : Loc → BitVec 256) (h g : Hash)
    (es fs : History size)

theorem ring_other_agreement
    (activeEq : d.active = e.active) (visitsEq : d.visits = e.visits)
    (examinedEq : d.examined = e.examined) (recordedEq : d.recorded = e.recorded)
    (hiddenEq : d.hidden es = e.hidden fs) (releaseEq : d.release h es = e.release g fs)
    (words : ∀ p, p ∉ msgCoordinates → h p = g p)
    (q : Query) (low : q.2.toNat % 256 = 231) (v : View (Empty × Coord)) :
    gateOther (d.four S h) h es q v = gateOther (e.four S g) g fs q v := by
  have bg : h q = g q := words q (fun mem => by
    have bad := messageCoordinate_low mem
    omega)
  have mid : d.M h = e.M g := by
    unfold M
    rw [visitsEq, activeEq]
    exact painted_middle_agreement _ words
  have quarter : d.Q S h = e.Q S g := by
    have W : (fun r : Ring => h (ringQuery r)) = fun r => g (ringQuery r) :=
      funext (ring_word_agreement words)
    unfold Q
    rw [activeEq, examinedEq, (common_packet_reply S words).1, W]
  apply ring_other_of_cells d e S h g es fs q v low bg
  · rw [mid]
  · intro r _
    unfold QData.ans
    rw [quarter, releaseEq]
  · intro r _
    rw [mid]
    simp only [MData.ans, MData.pick, Skipped, hiddenEq]
  · intro _
    rw [recordedEq]

#print axioms ring_other_agreement
end Menu
#print axioms painted_middle_agreement
#print axioms ring_word_agreement
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed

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

open Short2755.Primary.RootGame.FitsCert (P)

theorem seeded_ordered_inputs (t u : SeededMember a Q input)
    (same : tags t = tags u) :
    letI := seededMemberTab a Q input
    (data).cache t = (data).cache u ∧ (data).quarterExam t = (data).quarterExam u := by
  intro inst
  letI := seededMemberTab a Q input
  have receipt := seededReceiptAgreement a Q input b₀ desks d (pinnedReads f) menu t u same
  let offer := offerInputs input (pinnedReads f)
  have table : orderedTable base offer t = orderedTable base offer u := receipt.table
  have vec : ordinaryVector (base).row t = ordinaryVector (base).row u := receipt.vector
  have cache : orderedCache base offer t = orderedCache base offer u := by
    unfold orderedCache
    rw [table, vec] <;> rfl
  have labels : U ((base).row t).seed (ordinaryHash t) =
      U ((base).row u).seed (ordinaryHash u) := receipt.labels
  have zeros (p : P) : ordinaryZeros ((base).row t).seed (ordinaryHash t) p =
      ordinaryZeros ((base).row u).seed (ordinaryHash u) p := by
    unfold ordinaryZeros
    rw [labels]
  refine ⟨cache, ?_⟩
  change (orderedData base offer).quarterExam t = (orderedData base offer).quarterExam u
  simp only [orderedData, cache, table, zeros]

theorem seeded_shared_ring_options
    (b : (seededTags a Q input).B) (E : List (Entry images2752.sizes))
    (q : Query) (low : q.2.toNat % 256 = 231) :
    letI := seededMemberTab a Q input
    UniqueAt (OptionalWordAt copies b E q) := by
  intro inst
  letI := seededMemberTab a Q input
  apply seeded_ring_options_of_other a Q input b₀ desks d f menu b E q low
  intro i j es fs fi fj ti tj ei ej r s _ _
  have same : tags i.1 = tags j.1 :=
    (seeded_copy_selected_tag a Q input b₀ desks i.1 i.2).symm.trans
      (ti.trans (tj.symm.trans (seeded_copy_selected_tag a Q input b₀ desks j.1 j.2)))
  have agree := seededPaidTag_same_words a Q input b₀ i.1 j.1 same
  have seed : r.seed = s.seed := agree.2.1
  have words : ∀ p, p ∉ msgCoordinates → ordinaryHash i.1 p = ordinaryHash j.1 p :=
    fun p off => (agree.2.2 p off).symm
  obtain ⟨cache, exam⟩ := seeded_ordered_inputs a Q input b₀ desks d f menu i.1 j.1 same
  obtain ⟨releaseEq, hide⟩ := seeded_shared_fresh_grants a Q input b₀ desks d f menu i j
    es fs q d.profile d.cap fi fj (ei.trans ej.symm)
  rw [← seed]
  refine Menu.ring_other_agreement r.menu s.menu r.seed (ordinaryHash i.1) (ordinaryHash j.1)
    es fs ?_ ?_ ?_ ?_ ?_ releaseEq words q low emptyView
  · exact congrArg Supplier.Cache.active cache
  · exact congrArg Supplier.Cache.examined cache
  · funext x
    change (menu.examined x ∨ (data).quarterExam i.1 x) =
      (menu.examined x ∨ (data).quarterExam j.1 x)
    rw [exam]
  · funext x
    change ((menu.recorded x ∨ DirectGate.Direct x) ∨ extraRecorded ((data).cache i.1) x) =
      ((menu.recorded x ∨ DirectGate.Direct x) ∨ extraRecorded ((data).cache j.1) x)
    rw [cache]
  · change ((data).cache i.1).hidden (grantHide d.profile d.cap (ordinaryHash i.1)) es =
      ((data).cache j.1).hidden (grantHide d.profile d.cap (ordinaryHash j.1)) fs
    rw [cache]
    funext slot
    cases slot with
    | none => rfl
    | some s =>
      simp only [Supplier.Cache.hidden, hide]

theorem seeded_shared_ring_words
    (b : (seededTags a Q input).B) (E : List (Entry images2752.sizes))
    (q : Query) (low : q.2.toNat % 256 = 231) :
    letI := seededMemberTab a Q input
    Compatible (WordAt copies b E q) := by
  intro inst
  letI := seededMemberTab a Q input
  apply words_of_optional
  exact seeded_shared_ring_options a Q input b₀ desks d f menu b E q low

#print axioms seeded_shared_ring_options

theorem seeded_shared_header_options
    {policy : RawTable → Coins → Uniform2754.Compiler.History images2752.sizes → Query → Bool}
    (factor : ∀ t : SeededMember a Q input, d.release t =
      policy t.val.2.1.1 (coinAt (seededTags a Q input) a (domain a Q)
        (Tp (min 4 (Q - 2)) × Fin (decoded a Q input).N) t.val))
    (b : (seededTags a Q input).B) (E : List (Entry images2752.sizes))
    (q : Query) (header : (q.2.toNat % 256 = 0 ∨ q.2.toNat % 256 = 4) ∨
      q.2.toNat % 256 = 231) :
    letI := seededMemberTab a Q input
    UniqueAt (OptionalWordAt copies b E q) := by
  intro inst
  letI := seededMemberTab a Q input
  rcases header with upper | ring
  · exact seeded_shared_upper_options a Q input b₀ desks d f menu factor b E q upper
  · exact seeded_shared_ring_options a Q input b₀ desks d f menu b E q ring

#print axioms seeded_shared_header_options

theorem seeded_shared_common_desk
    {policy : RawTable → Coins → Uniform2754.Compiler.History images2752.sizes → Query → Bool}
    (factor : ∀ t : SeededMember a Q input, d.release t =
      policy t.val.2.1.1 (coinAt (seededTags a Q input) a (domain a Q)
        (Tp (min 4 (Q - 2)) × Fin (decoded a Q input).N) t.val))
    (bids : (seededTags a Q input).B → List (Entry images2752.sizes) → Query → Bid) :
    letI := seededMemberTab a Q input
    Realizable copies select bids := by
  intro inst
  letI := seededMemberTab a Q input
  exact seeded_shared_desk_of_ring_words a Q input b₀ desks d f menu factor bids
    (seeded_shared_ring_words a Q input b₀ desks d f menu)

#print axioms seeded_ordered_inputs
#print axioms seeded_shared_ring_words
#print axioms seeded_shared_common_desk
end
end Uniform2752.Reader.ConcreteKernel.InstalledPosterior
