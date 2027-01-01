import Uniform2752NonceTapePolicy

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


def ReleaseConsistent : Prop :=
  let rs := directRows d hb
  let B := installedDraw rs Q sites back
  ∀ (y z : carrier rs Q sites × Half × Half) (uy : B.usable y.1) (uz : B.usable z.1),
    (u.index y).1 = (u.index z).1 →
      d.release (indexAt rs Q sites back ⟨y.1,uy⟩) =
      d.release (indexAt rs Q sites back ⟨z.1,uz⟩)

theorem upperRows_iff :
    (∃ b : UpperBasis (PoolReadout.Basis a E),
      UpperRows (directRows d hb) Q sites back (fun z => (u.index z).1) b) ↔
        ReleaseConsistent d hb Q sites back u := by
  let rs := directRows d hb
  let B := installedDraw rs Q sites back
  let Z := carrier rs Q sites × Half × Half
  let b := fun z : Z => (u.index z).1
  constructor
  · rintro ⟨basis,origin⟩
    unfold ReleaseConsistent
    intro rs' B' y z uy uz same
    exact (origin y uy).release.trans
      ((congrArg basis.release same).trans (origin z uz).release.symm)
  · intro h
    let U := {z : Z // B.usable z.1}
    let rel := fun z : U => d.release (indexAt rs Q sites back ⟨z.val.1,z.property⟩)
    let L := fun c : PoolReadout.Basis a E =>
      if ex : ∃ z : U, b z.val = c then rel ex.choose else fun _ _ => false
    refine ⟨preBasis PoolReadout.raw L,?_⟩
    apply fromColumns rs Q sites back b hb PoolReadout.raw L
    apply beforeSource (directSource d) hb Q sites back b PoolReadout.raw L
    intro z ok t
    refine ⟨directRaw d hb Q sites back u z ok,?_⟩
    have ex : ∃ y : U, b y.val = b z := ⟨⟨z,ok⟩,rfl⟩
    change d.release t = L (b z)
    rw [show L (b z) = rel ex.choose from dif_pos ex]
    exact h z ex.choose.val ok ex.choose.property ex.choose_spec.symm

#print axioms upperRows_iff
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
