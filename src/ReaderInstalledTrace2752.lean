import ReaderInstalledQuarter2752
import Uniform2752NonceUsable

/-! Project the installed reader to RunGrid.gate. ReaderInstalledProducer2752 §7. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2752.Reader.PM
open CappedWriter (Trial)
open Channel Channel.Live
open Physical (Locator releasedAt isQuarter packed position_inj)
open Uniform2754.Calls.Wire (Position Ring widen)
open _root_.Alias29.U2754.DigestP (Point)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling (Ordinary)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open _root_.Uniform2752.Reader.Prep (Tags)
open _root_.Alias29.U2754.Images (request)
open _root_.Alias29.Contest (extend)
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
variable {V Ω C : Type} {D : Finset Query} {N : ℕ}

def Traced (B : Draw Ω Empty V N D) (trial : Ω × Half × Half → Trial Empty) : Prop :=
  ∀ (y : Ω × Half × Half) (u : B.usable y.1), ∃ d S h,
    Attached d S h (key y.2.1 y.2.2) (B.gate ⟨y.1,u⟩ y.2.1 y.2.2) ∧
      (trial y).P = d.point

section
variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary CappedWriter.size} {R : Type} [Fintype R]
    (rows : Member F T a D R → Row V)
variable [MemberTab (Member F T a D R) D]
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (n : ℕ) (back : LocalPool (Rows T a D R) D n → Half → Half → Tables D)

theorem tracedExpanded
    (trial : ((source rows).template sites).space n × Half × Half → Trial Empty)
    (point : ∀ (y : ((source rows).template sites).space n × Half × Half) (u : (((source rows).template sites).expanded n back).usable y.1),
      (trial y).P = (rows ((((source rows).template sites).link n).symm ⟨y.1,u⟩).1).menu.point) :
    Traced (((source rows).template sites).expanded n back) trial := by
  intro y u
  have a := attachedExpanded rows sites n back ⟨y.1,u⟩ y.2.1 y.2.2
  exact ⟨_,_,_,a,point y u⟩
end

def runGate (B : Draw Ω Empty V N D)
    (baseOf : Ω × Half × Half → C) (table : Ω × Half × Half → Tab D)
    (secret : C → SecretKey) (trial : Ω × Half × Half → Trial Empty)
    (trace : Traced B trial)
    (off : ∀ y : Ω × Half × Half, ¬ B.usable y.1 → ∀ u, (trial y).E u)
    (hash : ∀ y, (trial y).h = extend D ∅ (table y))
    (keyAt : ∀ y, secret (baseOf y) = (trial y).sk)
    (grid : ∀ (y : Ω × Half × Half) (u : B.usable y.1),
      OnDraw (trial y) B ⟨y.1,u⟩ y.2.1 y.2.2)
    (deep : ∀ c, deepQuery c ∈ D) (messages : ∀ r m, msg r m ∈ D)
    (z : Ω × Half × Half) (p : P) (a : VisitWitness (trial z) D C p)
    (src : AtSource baseOf table (compute secret) trial z a) : QuarterGate a V := by
  apply Classical.choice
  obtain ⟨y,j,old,_,le,first,pair⟩ := src.2
  have u := sourceUsable B trial off a old
  obtain ⟨d,S,h,atRow,point⟩ := trace y u
  have x := grid y u
  have key_eq := (keyAt y).trans x.seed
  have hash_eq := hash y
  rw [← old] at x point hash_eq
  exact ⟨quarterGate a x atRow point deep messages secret (baseOf y) key_eq
    (table y) hash_eq pair le first⟩

#print axioms tracedExpanded
#print axioms runGate
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
