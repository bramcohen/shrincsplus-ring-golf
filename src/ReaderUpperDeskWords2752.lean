import Uniform2752NonceDeskBackground
import Uniform2752NonceVisibleBackground
import Uniform2752NonceBuilderSchedule

/-! Option equality for the upper headers, including the false gate branch. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed

open ShrincsGolf Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open CappedWriter (size)
open Channel Channel.Live
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open _root_.Uniform2752.Reader.Prep (Tags)
open _root_.Uniform2752.Reader.PlaceLayers (cls)
open ReaderService ReaderService.VisibleDesk
open scoped Classical

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 220000
attribute [local irreducible] _root_.Alias29.U2754.Images.Bank.book

namespace Menu
variable {V : Type} (d : Menu V) (S : Loc → BitVec 256) (h : Hash)
    (es : History size) (q : Query) (v : View (Empty × Coord))

theorem rule_upperHeader (fixed : DirectGate.Fixed d)
    (low : q.2.toNat % 256 = 0 ∨ q.2.toNat % 256 = 4) :
    rule (d.layer S h) es q v =
      if (cls q).isSome then
        if d.upperRelease es q = true ∧ q = d.chainPacket q then some (h q) else none
      else some (h q) := by
  have shape : Shape q := .inr (.inl (by omega))
  obtain ⟨noDeep,noForm⟩ := shape_disj (d.layer S h) shape
  rw [rule, noDeep, if_neg noForm]
  change gateOther (d.four S h) h es q v = _
  have outside (hr : q ∉ (d.R S h).cells) (hu : q ∉ (d.upper h).cells) :
      gateOther (d.four S h) h es q v = some (h q) := by
    have off := gate_none_low (K := Empty) (d.upper h) (d.R S h) (d.Q S h) (d.release h)
      (d.M h) d.hidden (d.vs h) (d.fi h) (d.vo h) (d.un h) (d.live h) (by omega) hr hu
    rw [gateOther,off]
  cases clsEq : cls q with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, if_false]
    by_cases one : q.1 = 0
    · have dir : DirectGate.Direct q := ⟨one,low.symm,clsEq⟩
      obtain ⟨recorded,fixedQ⟩ := fixed q dir
      by_cases hr : q ∈ (d.R S h).cells
      · have decode : ((d.four S h) 2).decode q =
          some (⟨q,hr⟩ : {q // q ∈ (d.R S h).cells}) := by
          change (if e : q ∈ (d.R S h).cells then some ⟨q,e⟩ else none) = some ⟨q,hr⟩
          rw [dif_pos hr]
        rw [gateOther, gateAt_of_decode (d.four S h) (d.disjoint S h) decode]
        change (if d.recorded q then some (h q) else none) = _
        rw [if_pos recorded]
      · by_cases hu : q ∈ (d.upper h).cells
        · have decode : ((d.four S h) 3).decode q =
            some (⟨q,hu⟩ : {q // q ∈ (d.upper h).cells}) := by
            change (if e : q ∈ (d.upper h).cells then some ⟨q,e⟩ else none) = some ⟨q,hu⟩
            rw [dif_pos hu]
          have noChain : ¬ (d.upper h).chain q := by
            change ¬ (cls q).isSome = true
            simp [clsEq]
          rw [gateOther, gateAt_of_decode (d.four S h) (d.disjoint S h) decode]
          change (d.upper h).ans es q = some (h q)
          rw [UData.ans, if_neg noChain]
          change (if d.fixed q then some (h q) else none) = _
          rw [if_pos fixedQ]
        · exact outside hr hu
    · apply outside
      · intro hr
        exact one (Physical.recorded_one (d.Q S h) (d.M h) q
          ((Physical.mem_recorded (d.Q S h) (d.M h) (d.rawR h) q).mp hr))
      · intro hu
        have mem := (Physical.mem_upper (Physical.actualUpper d.keep) (d.rawUpper h) q).mp hu
        exact one (((Physical.actualUpper d.keep).header q mem).1)
  | some k =>
    have chain : (d.upper h).chain q := by
      change (cls q).isSome = true
      simp [clsEq]
    have hu : q ∈ (d.upper h).cells :=
      (Physical.mem_upper (Physical.actualUpper d.keep) (d.rawUpper h) q).mpr (.inl chain)
    have decode : ((d.four S h) 3).decode q =
        some (⟨q,hu⟩ : {q // q ∈ (d.upper h).cells}) := by
      change (if e : q ∈ (d.upper h).cells then some ⟨q,e⟩ else none) = some ⟨q,hu⟩
      rw [dif_pos hu]
    rw [gateOther, gateAt_of_decode (d.four S h) (d.disjoint S h) decode]
    simp only [Option.isSome_some, if_true]
    change (d.upper h).ans es q =
      if d.upperRelease es q = true ∧ q = d.chainPacket q then some (h q) else none
    rw [UData.ans, if_pos chain]
    change (if d.upperRelease es q = true then
        if q = d.chainPacket q then some (h q) else none else none) = _
    by_cases released : d.upperRelease es q = true <;> simp [released]

#print axioms rule_upperHeader
end Menu

private def eraseDeskEntry {sz : Sizes} : Entry sz → Event sz
  | .read q word => .read q word
  | .issue m _ payload => .issue m payload

private theorem erase_annotated_history {sz : Sizes} (opening : Message → Lookup) (es : History sz) :
    (es.map (annotate opening)).map eraseDeskEntry = es := by
  induction es with
  | nil => rfl
  | cons event es ih => cases event <;> simp [annotate, eraseDeskEntry, ih]

theorem ordinary_history_of_same_entries {sz : Sizes}
    {left right : Message → Lookup} {es fs : History sz}
    (same : es.map (annotate left) = fs.map (annotate right)) : es = fs := by
  have history := congrArg (List.map (eraseDeskEntry (sz := sz))) same
  rwa [erase_annotated_history, erase_annotated_history] at history

#print axioms ordinary_history_of_same_entries

namespace SignedRow

variable {J Z R : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} [Fintype R] {D : Finset Query}
    [MemberTab (Member F T a D R) D] {Q : ℕ}
    (d : DirectData (Member F T a D R)) (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D)

theorem compiled_chain_packet (t : Member F T a D R) :
    (compiled (directRows d hb) Q t).menu.chainPacket =
      UpperWalk.packet 0 (TopReplay.mixed t.val.2.1.1 (ordinaryHash t)) := by
  change (UpperWalk.undo t.val.2.1.1 (ordinaryHash t) D).packet hb = _
  exact UpperWalk.recover (UpperWalk.undo t.val.2.1.1 (ordinaryHash t) D) hb (ordinaryHash t)
    (fun q k tag _ => UpperWalk.undoPlaced t.val.2.1.1 (ordinaryHash t) hb q k tag)

variable {B : Type}

theorem ordinary_rule_upper_across (x y : PaidCopy (Member F T a D R) B (Q - 6))
    (raw : x.member.val.2.1.1 = y.member.val.2.1.1)
    (word : ∀ q : Query, q.2.toNat % 256 = 0 ∨ q.2.toNat % 256 = 4 →
      ordinaryHash x.member q = ordinaryHash y.member q)
    (es : History size) (q : Query) (low : q.2.toNat % 256 = 0 ∨ q.2.toNat % 256 = 4)
    (release : d.release x.member es q = d.release y.member es q) :
    (paidCopy d hb Q x).ruleAt es q = (paidCopy d hb Q y).ruleAt es q := by
  let r := compiled (directRows d hb) Q x.member
  let s := compiled (directRows d hb) Q y.member
  have mix : TopReplay.mixed x.member.val.2.1.1 (ordinaryHash x.member) =
      TopReplay.mixed y.member.val.2.1.1 (ordinaryHash y.member) := by
    funext p
    unfold TopReplay.mixed UpperWalk.mix
    cases e : cls p with
    | none => simp [e,raw]
    | some k =>
      have chain : (Physical.actualUpper (fun _ => False)).chain p := by
        change (cls p).isSome = true
        simp [e]
      obtain ⟨_,tag⟩ := (Physical.actualUpper (fun _ => False)).parsed p chain
      have htag : p.2.toNat % 256 = 0 ∨ p.2.toNat % 256 = 4 :=
        tag.elim (fun left => .inl left.1) (fun right => .inr right.1)
      simpa only [e, Option.isSome_some, if_true] using word p htag
  have packets : r.menu.chainPacket = s.menu.chainPacket :=
    (compiled_chain_packet (Q := Q) d hb x.member).trans
      ((congrArg (UpperWalk.packet 0) mix).trans (compiled_chain_packet (Q := Q) d hb y.member).symm)
  have released : r.menu.upperRelease es q = s.menu.upperRelease es q := release
  change rule (r.menu.layer r.seed (ordinaryHash x.member)) es q emptyView =
    rule (s.menu.layer s.seed (ordinaryHash y.member)) es q emptyView
  rw [Menu.rule_upperHeader _ _ _ _ _ _ (directFixed d hb Q x.member) low,
    Menu.rule_upperHeader _ _ _ _ _ _ (directFixed d hb Q y.member) low, packets, released, word q low]

theorem ordinary_options_upper {I : Type}
    (xs : I → PaidCopy (Member F T a D R) B (Q - 6))
    (raw : ∀ i j, (xs i).tag = (xs j).tag →
      (xs i).member.val.2.1.1 = (xs j).member.val.2.1.1)
    (words : ∀ i j, (xs i).tag = (xs j).tag →
      ∀ q : Query, q.2.toNat % 256 = 0 ∨ q.2.toNat % 256 = 4 →
        ordinaryHash (xs i).member q = ordinaryHash (xs j).member q)
    (release : ∀ i j, (xs i).tag = (xs j).tag → d.release (xs i).member = d.release (xs j).member)
    (b : B) (E : List (Entry size)) (q : Query) (low : q.2.toNat % 256 = 0 ∨ q.2.toNat % 256 = 4) :
    UniqueAt (OptionalWordAt (fun i => paidCopy d hb Q (xs i)) b E q) := by
  rintro left right ⟨_,_,i,es,_,ti,ei,rfl⟩ ⟨_,_,j,fs,_,tj,ej,rfl⟩
  have tag : (xs i).tag = (xs j).tag := ti.trans tj.symm
  have history : es = fs := ordinary_history_of_same_entries (ei.trans ej.symm)
  subst fs
  exact ordinary_rule_upper_across d hb (xs i) (xs j) (raw i j tag) (words i j tag) es q low
    (congrFun (congrFun (release i j tag) es) q)

theorem ordinary_words_upper {I : Type}
    (xs : I → PaidCopy (Member F T a D R) B (Q - 6))
    (raw : ∀ i j, (xs i).tag = (xs j).tag →
      (xs i).member.val.2.1.1 = (xs j).member.val.2.1.1)
    (words : ∀ i j, (xs i).tag = (xs j).tag →
      ∀ q : Query, q.2.toNat % 256 = 0 ∨ q.2.toNat % 256 = 4 →
        ordinaryHash (xs i).member q = ordinaryHash (xs j).member q)
    (release : ∀ i j, (xs i).tag = (xs j).tag → d.release (xs i).member = d.release (xs j).member)
    (b : B) (E : List (Entry size)) (q : Query) (low : q.2.toNat % 256 = 0 ∨ q.2.toNat % 256 = 4) :
    Compatible (WordAt (fun i => paidCopy d hb Q (xs i)) b E q) := by
  apply words_of_optional
  exact ordinary_options_upper d hb xs raw words release b E q low

#print axioms ordinary_options_upper
#print axioms ordinary_words_upper
#print axioms compiled_chain_packet
#print axioms ordinary_rule_upper_across
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
