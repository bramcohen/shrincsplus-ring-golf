import ReaderInstalledZeros2752
import ReaderInstalledMessage2752
import Uniform2752NonceDraw
import Uniform2752NonceLaunch

/-! The old visit uses the actual gate of its usable draw. ReaderInstalledProducer2752 §6. -/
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

theorem drawKeeps {w : Trial Empty} (x : OnDraw w B ω i j) :
    Keeps (B.gate ω i j) D w.h := by
  intro q mem off
  rw [x.hash,Draw.lastTable,dif_pos ω.property]
  simp only [extend,dif_pos mem]
  change B.oracle ω i j q = _
  change q ∉ freeP (B.gate ω i j).fams (B.gate ω i j).Δ (B.gate ω i j).sk at off
  rw [B.hd,B.hk] at off
  let L := B.layer ω
  let mask := N0 L (N1 (B.gate ω i j).fams)
  let schedule := sched (schema L).service mask (B.tree ω) (B.labels ω) (key i j)
    (uses_schema (n := N) (schema L))
  apply dest_same schedule (B.gate ω i j).T (B.suffix ω)
  intro u e
  exact off (schedule.inN (B.suffix ω) u q e)

def quarterGate {v : Trial Empty} {p : P} (a : VisitWitness v D C p)
    (x : OnDraw a.old B ω i j)
    (atRow : Attached d S h (key i j) (B.gate ω i j))
    (point : a.old.P = d.point)
    (deep : ∀ c, deepQuery c ∈ D) (messages : ∀ r m, msg r m ∈ D)
    (secret : C → SecretKey) (b : C) (key_eq : secret b = key i j)
    (t : Tab D) (hash : a.old.h = extend D ∅ t)
    (pair : a.pair.zeros = deepAtPlace p (compute secret p) b t)
    {u : ℕ} (le : a.stop ≤ u) (first : a.old.First u p) :
    QuarterGate a V := by
  have size := x.size
  subst N
  have keep := drawKeeps x
  have service : a.old.p = (schema (B.gate ω i j).Δ).service (B.suffix ω) := by
    rw [B.hd,x.service] <;> rfl
  have layout : ∀ r : Ring, isQuarter r →
      (B.gate ω i j).Q.zeros r = locator r.p r.site := by
    intro r _
    rw [atRow.quarter] <;> rfl
  have rel : (B.gate ω i j).zavail = available a.old.P a.old.h d.profile d.cap := by
    rw [point]
    exact release_eq atRow keep messages
  refine ⟨B.gate ω i j,B.suffix ω,service,?_,?_,?_,locator,layout,
    pair.trans (zeros atRow keep deep t hash secret b key_eq p),?_⟩
  · rw [x.event,x.labels,x.tree,B.hd] <;> rfl
  · rw [atRow.quarter] <;> rfl
  · rw [atRow.families]
    exact d.disjoint S h
  · intro k hk
    exact hidden a.old _ _ service d.profile d.cap rel layout first
      (le_trans hk.le le) a.pair.zeros

#print axioms drawKeeps
#print axioms quarterGate
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
