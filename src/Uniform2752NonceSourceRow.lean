import ReaderInstalledTrace2752
import Uniform2752NonceReplayFields

/-! See NonceRun2752.md. -/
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

variable {V : Type} {d : Menu V} {S : Loc → BitVec 256} {h H : Hash}
    {sk : SecretKey} {G : ReaderGateP CappedWriter.size Empty V} {D : Finset Query}
open _root_.Alias29.U2752.Coupled (dest_same)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)

variable {Ω C : Type} {N : ℕ} {B : Draw Ω Empty V N D}
    {ω : {o // B.usable o}} {i j : Half}

theorem quarterGateRow {v : Trial Empty} {p : P} (a : VisitWitness v D C p)
    (x : OnDraw a.old B ω i j)
    (atRow : Attached d S h (key i j) (B.gate ω i j))
    (point : a.old.P = d.point)
    (deep : ∀ c, deepQuery c ∈ D) (messages : ∀ r m, msg r m ∈ D)
    (secret : C → SecretKey) (b : C) (key_eq : secret b = key i j)
    (t : Tab D) (hash : a.old.h = extend D ∅ t)
    (pair : a.pair.zeros = deepAtPlace p (compute secret p) b t)
    {u : ℕ} (le : a.stop ≤ u) (first : a.old.First u p) :
    (quarterGate a x atRow point deep messages secret b key_eq t hash pair le first).G =
      B.gate ω i j := by
  have size := x.size
  subst N
  rfl

#print axioms quarterGateRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed

namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2752.Reader.PM
open CappedWriter (Trial programs PanelData)
open Channel Channel.Live
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open _root_.Alias29.Contest (extend)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
attribute [local irreducible] _root_.Alias29.U2754.Images.Bank.book
variable {V Ω C : Type} {D : Finset Query} {N : ℕ}
    (B : Draw Ω Empty V N D)
    (baseOf : Ω × Half × Half → C) (table : Ω × Half × Half → Tab D)
    (secret : C → SecretKey) (tr : Ω × Half × Half → Trial Empty)

structure SourceRow (z : Ω × Half × Half) {p : P}
    (a : VisitWitness (tr z) D C p) where
  y : Ω × Half × Half
  useRow : B.usable y.1
  old : a.old = tr y
  same : baseOf y = baseOf z
  g : QuarterGate a V
  actual : g.G = B.gate ⟨y.1,useRow⟩ y.2.1 y.2.2

def sourceRow
    (trace : Traced B tr)
    (off : ∀ y : Ω × Half × Half, ¬ B.usable y.1 → ∀ u, (tr y).E u)
    (hash : ∀ y, (tr y).h = extend D ∅ (table y))
    (keyAt : ∀ y, secret (baseOf y) = (tr y).sk)
    (grid : ∀ (y : Ω × Half × Half) (u : B.usable y.1),
      OnDraw (tr y) B ⟨y.1,u⟩ y.2.1 y.2.2)
    (deep : ∀ c, deepQuery c ∈ D) (messages : ∀ r m, msg r m ∈ D)
    (z : Ω × Half × Half) (p : P) (a : VisitWitness (tr z) D C p)
    (src : AtSource baseOf table (compute secret) tr z a) : SourceRow B baseOf tr z a := by
  apply Classical.choice
  obtain ⟨y,j,old,same,le,first,pair⟩ := src.2
  have u := sourceUsable B tr off a old
  obtain ⟨d,S,h,atRow,point⟩ := trace y u
  have x := grid y u
  have key_eq := (keyAt y).trans x.seed
  have hash_eq := hash y
  rw [← old] at x point hash_eq
  exact ⟨y,u,old,same,quarterGate a x atRow point deep messages secret (baseOf y)
    key_eq (table y) hash_eq pair le first,quarterGateRow a x atRow point deep messages
      secret (baseOf y) key_eq (table y) hash_eq pair le first⟩

#print axioms sourceRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
