import Uniform2752NonceAlignedPadding
import Uniform2752NonceVisibleTape

/-! See ReaderBackgroundHeaders2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf Finset
open CappedWriter (size)
open Channel Channel.Live Uniform2752.Reader.PM
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open _root_.Uniform2752.Reader.Prep (Tags)
open _root_.Alias29.Contest (extend)
open _root_.Uniform2752.Reader.ConcreteKernel (cleanTab)
open Physical (isQuarter)
open ReaderService.VisibleDesk
open scoped Classical

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
attribute [local irreducible] _root_.Alias29.U2754.Images.Bank.book

def EditedOrGatedHeader (q : Query) : Prop :=
  q.2.toNat % 256 = 0 ∨ q.2.toNat % 256 = 3 ∨
    q.2.toNat % 256 = 4 ∨ q.2.toNat % 256 = 231

namespace Menu

theorem rule_off_gate_headers {V : Type} (d : Menu V) (S : Loc → BitVec 256) (h : Hash)
    (es : History size) (q : Query) (v : View (Empty × Coord))
    (zero : q.2.toNat % 256 ≠ 0) (four : q.2.toNat % 256 ≠ 4)
    (ring : q.2.toNat % 256 ≠ 231) :
    rule (d.layer S h) es q v = some (h q) := by
  have hr : q ∉ (d.R S h).cells := by
    intro member
    have header := Physical.recorded_low (d.Q S h) (d.M h) (d.rawR h) q member
    omega
  have hu : q ∉ (d.upper h).cells := by
    intro member
    have header := Physical.upper_low (Physical.actualUpper d.keep) (d.rawUpper h) q member
    omega
  have noDeep : deepAt (d.layer S h) q = none := by
    cases eq : deepAt (d.layer S h) q with
    | none => rfl
    | some cell =>
      have header := deep_low cell
      rw [(deepAt_some (d.layer S h) eq).2.2] at header
      exact (ring header).elim
  have noGate : gateAt (d.four S h) q = none :=
    gate_none_low (K := Empty) (d.upper h) (d.R S h) (d.Q S h) (d.release h)
      (d.M h) d.hidden (d.vs h) (d.fi h) (d.vo h) (d.un h) (d.live h) ring hr hu
  rw [rule, noDeep]
  by_cases form : Form q
  · rw [if_pos form] <;> rfl
  · rw [if_neg form]
    change gateOther (d.four S h) h es q v = some (h q)
    rw [gateOther, noGate]

#print axioms rule_off_gate_headers
end Menu

namespace SignedRow

variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    [MemberTab (Member F T a D R) D] {Q : ℕ} {B I : Type}
    {xs : I → PaidCopy (Member F T a D R) B (Q - 6)} {tags : B → TagRecord D}
    (d : DirectData (Member F T a D R)) (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D)

theorem ordinaryRule_of_ungated (x : PaidCopy (Member F T a D R) B (Q - 6))
    (es : History size) (q : Query) (zero : q.2.toNat % 256 ≠ 0)
    (four : q.2.toNat % 256 ≠ 4) (ring : q.2.toNat % 256 ≠ 231) :
    (paidCopy d hb Q x).ruleAt es q = some (ordinaryHash x.member q) :=
  Menu.rule_off_gate_headers _ _ _ _ _ _ zero four ring

theorem ordinaryRule_off_headers (x : PaidCopy (Member F T a D R) B (Q - 6))
    (es : History size) {q : Query} (off : ¬ EditedOrGatedHeader q) :
    (paidCopy d hb Q x).ruleAt es q = some (ordinaryHash x.member q) :=
  ordinaryRule_of_ungated d hb x es q (fun e => off (.inl e))
    (fun e => off (.inr (.inr (.inl e)))) (fun e => off (.inr (.inr (.inr e))))

theorem hash_off_headers (aligned : MemberAlignment Q xs tags)
    {i j : I} (tag : (xs i).tag = (xs j).tag) {q : Query} (off : ¬ EditedOrGatedHeader q) :
    ordinaryHash (xs i).member q = ordinaryHash (xs j).member q := by
  by_cases hq : q ∈ D
  · have cleanEq :
        cleanTab (MemberTab.tab (xs i).member) = cleanTab (MemberTab.tab (xs j).member) := by
      rw [← (aligned i).2.1, ← (aligned j).2.1, tag]
    have message : q.2.toNat % 256 ≠ 3 := fun e => off (.inr (.inl e))
    have quarter : ¬ ∃ r, isQuarter r ∧ ringQuery r = q := by
      rintro ⟨r,_,eq⟩
      have header := congrArg (fun p : Query => p.2.toNat % 256) eq
      simp only [ringQuery, BitVec.toNat_ofNat, Nat.mod_eq_of_lt r.bound, ring_low] at header
      exact off (.inr (.inr (.inr header.symm)))
    have atq := congrFun cleanEq (⟨q,hq⟩ : D)
    simpa only [ordinaryHash, extend, dif_pos hq, cleanTab, if_neg message,
      Uniform2752.Reader.PM.mask, if_neg quarter] using atq
  · simp only [ordinaryHash, extend, dif_neg hq]

theorem optionalWords_off_headers (aligned : MemberAlignment Q xs tags)
    (b : B) (E : List (ReaderService.Entry size)) {q : Query} (off : ¬ EditedOrGatedHeader q) :
    UniqueAt (OptionalWordAt (fun i => paidCopy d hb Q (xs i)) b E q) := by
  rintro x y ⟨_,_,i,es,_,bi,_,rfl⟩ ⟨_,_,j,fs,_,bj,_,rfl⟩
  rw [ordinaryRule_off_headers d hb (xs i) es off, ordinaryRule_off_headers d hb (xs j) fs off]
  exact congrArg some (hash_off_headers aligned (bi.trans bj.symm) off)

theorem paidWords_of_headers (aligned : MemberAlignment Q xs tags)
    (remaining : ∀ b E q, EditedOrGatedHeader q →
      Compatible (WordAt (fun i => paidCopy d hb Q (xs i)) b E q)) :
    ∀ b E q, Compatible (WordAt (fun i => paidCopy d hb Q (xs i)) b E q) := by
  intro b E q
  by_cases h : EditedOrGatedHeader q
  · exact remaining b E q h
  · exact words_of_optional _ _ _ _ (optionalWords_off_headers d hb aligned b E h)

#print axioms ordinaryRule_of_ungated
#print axioms ordinaryRule_off_headers
#print axioms hash_off_headers
#print axioms optionalWords_off_headers
#print axioms paidWords_of_headers
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
