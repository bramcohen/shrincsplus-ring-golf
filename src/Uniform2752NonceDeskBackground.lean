import Uniform2752NonceVisibleSupport
import ReaderInstalledMessage2752

/-! NonceDeskBackground2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open CappedWriter (size programs)
open Channel Channel.Live Uniform2752.Reader.PM
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open _root_.Uniform2752.Reader.Prep (Tags)
open _root_.Alias29.U2754.Images
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
attribute [local irreducible] Bank.book

open _root_.Alias29.U2752 (legacy2752)

namespace Menu
variable {V : Type} (d : Menu V) (S : Loc → BitVec 256) (h : Hash)
    {q : Query} (low : q.2.toNat % 256 = 255 ∨ q.2.toNat % 256 = 3)

include low in
theorem outside_low : q ∉ (d.R S h).cells ∧ q ∉ (d.upper h).cells := by
  constructor
  · intro m
    have := Physical.recorded_low (d.Q S h) (d.M h) (d.rawR h) q m
    omega
  · intro m
    have := Physical.upper_low (Physical.actualUpper d.keep) (d.rawUpper h) q m
    omega

include low in
theorem rule_low (es : History size) (v : View (Empty × Coord)) :
    rule (d.layer S h) es q v = some (h q) := by
  obtain ⟨hr,hu⟩ := d.outside_low S h low
  have gate : gateAt (d.four S h) q = none :=
    gate_none_low (K := Empty) (d.upper h) (d.R S h) (d.Q S h) (d.release h)
      (d.M h) d.hidden (d.vs h) (d.fi h) (d.vo h) (d.un h) (d.live h) (by omega) hr hu
  have shape : Shape q := Or.inr (Or.inl (by refine ⟨?_,?_,?_⟩ <;> omega))
  obtain ⟨dn,nf⟩ := shape_disj (d.layer S h) shape
  rw [rule, dn]
  simp only [if_neg nf]
  change gateOther (d.four S h) h es q v = _
  rw [gateOther,gate]

include low in
theorem table_low (T : Query → BitVec 256) (sk : SecretKey)
    (pc : Place (d.four S h) (d.layer S h) h sk T) : T q = h q := by
  obtain ⟨hr,hu⟩ := d.outside_low S h low
  exact low_bg (K := Empty) (d.upper h) (d.R S h) (d.Q S h) (d.release h)
    (d.M h) d.hidden (d.vs h) (d.fi h) (d.vo h) (d.un h) (d.live h)
    T (d.layer S h) h sk pc low hr hu

#print axioms outside_low
#print axioms rule_low
#print axioms table_low
end Menu

namespace SignedRow
variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    [MemberTab (Member F T a D R) D]

    (d : DirectData (Member F T a D R)) (hb : Bank.book ⊆ D) (Q : ℕ)
open Short2755.Primary.RootGame.Alias29.External (Game config)
open Short2755.Primary.RootGame.Alias29.External.Projection (Starts DigTab opening FibTab)
open ReaderService ReaderService.VisibleDesk

variable {B : Type}

variable (x : PaidCopy (Member F T a D R) B (Q - 6))

theorem ordinaryLow (es : History size) (q : Query)
    (low : q.2.toNat % 256 = 255 ∨ q.2.toNat % 256 = 3) :
    (paidCopy d hb Q x).answer es q = ordinaryHash x.member q := by
  simp only [ordinaryWord, Menu.rule_low _ _ _ low, Option.getD_some]

#print axioms ordinaryLow
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
