import ReaderReachedGrants2752
import ReaderQuarterSpliceInverse2752

/-! The decoded deep branch compares options before either fallback.
See ReaderDeepDeskWords2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed

open ShrincsGolf Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open CappedWriter (size)
open Channel Channel.Live
open _root_.Uniform2752.Reader.ConcreteKernel (deepQuery_off_message msgCoordinates)
open _root_.Uniform2752.Reader.QuarterShift
open scoped Classical

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 24000

theorem common_packet_reply (S : Loc → BitVec 256) {h g : Hash}
    (words : ∀ q, q ∉ msgCoordinates → h q = g q) :
    U S h = U S g ∧ reply S h (U S h) = reply S g (U S g) := by
  have atPacket (u : Loc → Lab) (l : Loc) : h (packet u l) = g (packet u l) :=
    words _ (deepQuery_off_message (l, operands u l))
  have labels : U S h = U S g := labels_eq S h g (fun l _ _ => atPacket _ l)
  refine ⟨labels, ?_⟩
  rw [labels]
  funext l
  unfold reply
  rw [atPacket]

namespace Menu
variable {V : Type} (d e : Menu V) (S : Loc → BitVec 256) (h g : Hash)
    (es fs : History size)

theorem deep_option_congr
    (words : ∀ q, q ∉ msgCoordinates → h q = g q)
    (releaseEq : d.release h es = e.release g fs) (c : DCell) :
    deepRule (d.layer S h) es c = deepRule (e.layer S g) fs c := by
  obtain ⟨labels, answers⟩ := common_packet_reply S words
  have operandsEq : gen (d.layer S h) c.1 = gen (e.layer S g) c.1 := by
    change operands (U S h) c.1 = operands (U S g) c.1
    rw [labels]
  have missing : miss (d.layer S h) es c = miss (e.layer S g) fs c := by
    unfold miss
    have avail : (d.layer S h).avail es = (e.layer S g).avail fs := releaseEq
    rw [avail] <;> rfl
  have value : (d.layer S h).D c.1 ((d.layer S h).U c.1) =
      (e.layer S g).D c.1 ((e.layer S g).U c.1) := congrFun answers c.1
  unfold deepRule
  rw [operandsEq, missing, value] <;> rfl

theorem rule_of_nondeep_gate
    (words : ∀ p, p ∉ msgCoordinates → h p = g p)
    (releaseEq : d.release h es = e.release g fs)
    (q : Query) (off : q ∉ msgCoordinates) (v : View (Empty × Coord))
    (other : deepAt (d.layer S h) q = none → ¬ Form q →
      gateOther (d.four S h) h es q v = gateOther (e.four S g) g fs q v) :
    rule (d.layer S h) es q v = rule (e.layer S g) fs q v := by
  have decoded : deepAt (e.layer S g) q = deepAt (d.layer S h) q := rfl
  unfold rule
  rw [decoded]
  cases hit : deepAt (d.layer S h) q with
  | some c => exact deep_option_congr d e S h g es fs words releaseEq c
  | none =>
    by_cases form : Form q
    · simp only [if_pos form]
      exact congrArg some (words q off)
    · simp only [if_neg form]
      exact other hit form

#print axioms deep_option_congr
#print axioms rule_of_nondeep_gate
end Menu
#print axioms common_packet_reply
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

open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (deepAt Form gateOther rule)

theorem seeded_ring_options_of_other
    (b : (seededTags a Q input).B) (E : List (Entry images2752.sizes))
    (q : Query) (low : q.2.toNat % 256 = 231) :
    letI := seededMemberTab a Q input
    let rows := prepare (compiled (directRows data (bank a Q)) Q)
    (∀ (i j : SeededMember a Q input × Tp (Q - 6)) es fs,
      (copies i).Fresh es q → (copies j).Fresh fs q →
      (copies i).tag = b → (copies j).tag = b →
      (copies i).entries es = E → (copies j).entries fs = E →
      let r := rows i.1
      let s := rows j.1
      deepAt (r.menu.layer r.seed (ordinaryHash i.1)) q = none → ¬ Form q →
      gateOther (r.menu.four r.seed (ordinaryHash i.1)) (ordinaryHash i.1) es q emptyView =
        gateOther (s.menu.four s.seed (ordinaryHash j.1)) (ordinaryHash j.1) fs q emptyView) →
    UniqueAt (OptionalWordAt copies b E q) := by
  intro inst rows other
  letI := seededMemberTab a Q input
  rintro left right ⟨_,_,i,es,fi,ti,ei,rfl⟩ ⟨_,_,j,fs,fj,tj,ej,rfl⟩
  have same : tags i.1 = tags j.1 :=
    (seeded_copy_selected_tag a Q input b₀ desks i.1 i.2).symm.trans
      (ti.trans (tj.symm.trans (seeded_copy_selected_tag a Q input b₀ desks j.1 j.2)))
  have agree := seededPaidTag_same_words a Q input b₀ i.1 j.1 same
  let r := rows i.1
  let s := rows j.1
  have seed : r.seed = s.seed := agree.2.1
  have words : ∀ p, p ∉ msgCoordinates → ordinaryHash i.1 p = ordinaryHash j.1 p :=
    fun p off => (agree.2.2 p off).symm
  have off : q ∉ msgCoordinates := by
    intro mem
    have bad := messageCoordinate_low mem
    omega
  have grant : r.menu.release (ordinaryHash i.1) es = s.menu.release (ordinaryHash j.1) fs :=
    (seeded_shared_fresh_grants a Q input b₀ desks d f menu i j es fs q
      d.profile d.cap fi fj (ei.trans ej.symm)).1
  change rule (r.menu.layer r.seed (ordinaryHash i.1)) es q emptyView =
    rule (s.menu.layer s.seed (ordinaryHash j.1)) fs q emptyView
  rw [← seed]
  apply Menu.rule_of_nondeep_gate _ _ _ _ _ _ _ words grant q off emptyView
  intro hit nf
  have gates := other i j es fs fi fj ti tj ei ej hit nf
  rw [← seed] at gates
  exact gates

#print axioms seeded_ring_options_of_other
end
end Uniform2752.Reader.ConcreteKernel.InstalledPosterior
