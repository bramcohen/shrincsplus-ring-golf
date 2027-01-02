import Uniform2752NoncePinnedReads
import Uniform2752NoncePointOffers

/-! NoncePinnedReads2752. -/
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



variable (t : Member F T a D R) {sk : SecretKey}
    {G : ReaderGateP size Empty Supplier.Var} (g : Hash)

abbrev pinnedMenu :=
  (compiled (orderedRows d (pinnedOffers input f) hb) Q t).menu

theorem pinnedPointOffMask
    (att : Attached (pinnedMenu input d f hb Q t) (d.row t).seed (ordinaryHash t) sk G)
    (off : ∀ q ∈ D, q ∉ freeP G.fams G.Δ G.sk → g q = ordinaryHash t q) :
    let Z := pointAt d (pinnedOffers input f) t
    let h := ordinaryHash t
    Z.table g = Z.table h ∧ Z.requests g = Z.requests h ∧ Z.quarter g = Z.quarter h :=
  PointOwner.pointCacheOffMask
    (pointAt_fits d (pinnedOffers input f) hb Q t) att hb off

theorem pinnedOffersOffMask
    (att : Attached (pinnedMenu input d f hb Q t) (d.row t).seed (ordinaryHash t) sk G)
    (off : ∀ q ∈ D, q ∉ freeP G.fams G.Δ G.sk → g q = ordinaryHash t q) :
    let Y := PointOwner.offers input (pointAt d (pinnedReads f) t) t.val.2.1.1 g
    let Z := pointAt d (pinnedOffers input f) t
    let h := ordinaryHash t
    Y.table g = Z.table h ∧ Y.requests g = Z.requests h ∧ Y.quarter g = Z.quarter h :=
  PointOwner.offersOffMask (raw := t.val.2.1.1) (h := ordinaryHash t) (g := g)
    input (pointAt d (pinnedReads f) t) (pointAt_fits d (pinnedOffers input f) hb Q t)
    att hb rfl off

#print axioms pinnedPointOffMask
#print axioms pinnedOffersOffMask
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
