import Uniform2752NoncePresentCache

/-! NonceOverlayCache2752. -/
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
namespace SignedRow
variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    [MemberTab (Member F T a D R) D]
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (d : DirectData (Member F T a D R)) (f : OwnerInputs (Member F T a D R))
    (hb : Bank.book ⊆ D) (Q : ℕ)
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)


open Short2755.Primary.RootGame.FitsCert (P)
open Count (Snapshot)
variable (t v : Member F T a D R) (i j : Half)
    (seed : (d.row v).seed = (d.row t).seed)
    (start : f.start v = f.start t) (higher : f.higher v = f.higher t)
    (off : let G := (directPlan hb Q sites (orderedData d f)).gate t i j
           ∀ q ∈ D, q ∉ freeP G.fams G.Δ G.sk → ordinaryHash v q = ordinaryHash t q)

include seed start higher off in
theorem cacheOffMask (one : f.one v = f.one t) (two : f.two v = f.two t) :
    orderedCache d f v = orderedCache d f t ∧
    (orderedData d f).quarterExam v = (orderedData d f).quarterExam t := by
  obtain ⟨table,zeros,present⟩ := orderedOffMask d f hb Q sites t v i j seed start higher off
  have same : _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.PresentEq (orderedTable d f t)
      (ordinaryVector d.row v) (ordinaryVector d.row t) := present
  have cache : orderedCache d f v = orderedCache d f t := by
    unfold orderedCache
    rw [table,one,two]
    exact same.cache_eq (fun _ _ ok => orderedCovered d f ok) _ _
  refine ⟨cache,?_⟩
  have zs := funext zeros
  simp only [orderedData,table,cache,zs]

#print axioms cacheOffMask
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
