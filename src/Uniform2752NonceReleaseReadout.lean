import Uniform2752NonceUpperCriterion

/-! NonceUpperCriterion2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open CappedWriter (size programs)
open Channel Channel.Live Uniform2752.Reader.PM
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg Coins)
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
    (d : DirectData (Member F T a D R)) (hb : Bank.book ⊆ D) (Q : ℕ)
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)
    {E : Type}
    (u : PoolReadout (installedDraw (directRows d hb) Q sites back) a sites E)


theorem upperRows_of_raw_coin
    (same : ∀ t v : Member F T a D R, t.val.2.1.1 = v.val.2.1.1 →
      coinAt T a D R t.val = coinAt T a D R v.val → d.release t = d.release v) :
    ∃ b : UpperBasis (PoolReadout.Basis a E),
      UpperRows (directRows d hb) Q sites back (fun z => (u.index z).1) b := by
  apply (upperRows_iff d hb Q sites back u).mpr
  unfold ReleaseConsistent
  intro rs B y z uy uz eq
  apply same
  · exact (directRaw d hb Q sites back u y uy).trans
      ((congrArg PoolReadout.raw eq).trans (directRaw d hb Q sites back u z uz).symm)
  · have cy := (memberTape rs Q sites back y uy).trans (u.tapeAt y)
    have cz := (memberTape rs Q sites back z uz).trans (u.tapeAt z)
    exact cy.trans ((congrArg PoolReadout.tape eq).trans cz.symm)

theorem upperRows_of_policy
    (policy : RawTable → Coins → History size → Query → Bool)
    (eq : ∀ t : Member F T a D R, d.release t = policy t.val.2.1.1 (coinAt T a D R t.val)) :
    ∃ b : UpperBasis (PoolReadout.Basis a E),
      UpperRows (directRows d hb) Q sites back (fun z => (u.index z).1) b := by
  apply upperRows_of_raw_coin d hb Q sites back u
  intro t v raw coins
  rw [eq t,eq v,raw,coins]

#print axioms upperRows_of_raw_coin
#print axioms upperRows_of_policy
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
