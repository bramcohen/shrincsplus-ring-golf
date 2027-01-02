import Uniform2752NonceWinnerRoom

/-! NonceWinnerColumns2752. -/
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


abbrev directPlan (e : DirectData (Member F T a D R)) :=
  plan (compiled (directRows e hb) Q) sites

theorem winnerMask (i j : Half) (t : Member F T a D R) :
    (directPlan hb Q sites (winnerOrdered input d f hb Q)).mask i j D t =
      (directPlan hb Q sites (orderedData d (offerInputs input f))).mask i j D t := by
  funext q
  rfl

theorem winnerFixedTable (i j : Half) (t : Member F T a D R) :
    (directPlan hb Q sites (winnerOrdered input d f hb Q)).fixedTable i j D t =
      (directPlan hb Q sites (orderedData d (offerInputs input f))).fixedTable i j D t := by
  funext q
  rfl

theorem orderedData_eq
    (cache : d.cache = (orderedData d (offerInputs input f)).cache)
    (exam : d.quarterExam = (orderedData d (offerInputs input f)).quarterExam) :
    orderedData d (offerInputs input f) = d := by
  let O := orderedData d (offerInputs input f)
  change { d with cache := O.cache, quarterExam := O.quarterExam } = d
  change d.cache = O.cache at cache
  change d.quarterExam = O.quarterExam at exam
  rw [← cache,← exam]

def winnerColumnLaw
    (L : ColumnLaw (directPlan hb Q sites (orderedData d (offerInputs input f)))
      (coinAt T a D R) (originalAt T a D R installationSeed sites)) :
    ColumnLaw (directPlan hb Q sites (winnerOrdered input d f hb Q))
      (coinAt T a D R) (originalAt T a D R installationSeed sites) where
  sample := L.sample
  law := L.law
  live_eq i j t z := by
    rw [winnerMask,winnerFixedTable]
    exact L.live_eq i j t z

#print axioms winnerMask
#print axioms winnerFixedTable
#print axioms orderedData_eq
#print axioms winnerColumnLaw
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
