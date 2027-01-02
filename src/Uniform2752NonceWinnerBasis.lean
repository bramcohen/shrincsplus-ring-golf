import Uniform2752NonceWinnerCapacity

/-! NonceWinnerBasis2752. -/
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

open Short2755.Primary.RootGame.FitsCert (P)
section
variable (d : DirectData (Member F T a D R)) (hb : Bank.book ⊆ D)
    (Q : ℕ) (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)
    (inside : trialSites a Q ⊆ D) {E : Type}
    (u : PoolReadout (installedDraw (directRows d hb) Q sites back) a sites E)


private theorem factorsOn {X Y Z : Type} (live : X → Prop) (base : X → Y)
    (value : ∀ x, live x → Z) (fallback : Z)
    (same : ∀ x y hx hy, base x = base y → value x hx = value y hy) :
    ∃ L : Y → Z, ∀ x hx, value x hx = L (base x) := by
  let hit (y : Y) := ∃ x, live x ∧ base x = y
  let L (y : Y) := if h : hit y then value h.choose h.choose_spec.1 else fallback
  refine ⟨L,?_⟩
  intro x hx
  have h : hit (base x) := ⟨x,hx,rfl⟩
  unfold L
  rw [dif_pos h]
  exact same _ _ _ _ h.choose_spec.2.symm

def ReleaseOnBase : Prop :=
  let rs := directRows d hb
  let B := installedDraw rs Q sites back
  ∀ (y z : carrier rs Q sites × Half × Half) (hy : B.usable y.1) (hz : B.usable z.1),
    (u.index y).1 = (u.index z).1 →
    d.release (indexAt rs Q sites back ⟨y.1,hy⟩) =
      d.release (indexAt rs Q sites back ⟨z.1,hz⟩)

theorem upperRows_iff_release :
    (∃ k : UpperBasis (PoolReadout.Basis a E), UpperRows (directRows d hb) Q sites back
      (fun z => (u.index z).1) k) ↔ ReleaseOnBase d hb Q sites back u := by
  let rs := directRows d hb
  let B := installedDraw rs Q sites back
  let X := carrier rs Q sites × Half × Half
  let b := fun z : X => (u.index z).1
  let r := fun (z : X) (h : B.usable z.1) => d.release (indexAt rs Q sites back ⟨z.1,h⟩)
  constructor
  · rintro ⟨k,ok⟩
    intro y z hy hz eq
    have left : r y hy = k.release (b y) := (ok y hy).release
    have right : r z hz = k.release (b z) := (ok z hz).release
    exact left.trans ((congrArg k.release eq).trans right.symm)
  · intro same
    obtain ⟨L,hL⟩ := factorsOn (fun z : X => B.usable z.1) b r (fun _ _ => false) same
    refine ⟨preBasis PoolReadout.raw L,?_⟩
    apply fromColumns rs Q sites back b hb PoolReadout.raw L
    apply beforeSource (directSource d) hb Q sites back b PoolReadout.raw L
    intro z ok t
    exact ⟨directRaw d hb Q sites back u z ok,hL z ok⟩

theorem releaseOnBase_of_raw
    (policy : RawTable → History size → Query → Bool)
    (raw : ∀ t, d.release t = policy t.val.2.1.1) :
    ReleaseOnBase d hb Q sites back u := by
  intro y z hy hz eq
  have e := (directRaw d hb Q sites back u y hy).trans
    ((congrArg PoolReadout.raw eq).trans (directRaw d hb Q sites back u z hz).symm)
  rw [raw,raw]
  exact congrArg policy e

#print axioms factorsOn
#print axioms upperRows_iff_release
#print axioms releaseOnBase_of_raw
end
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
