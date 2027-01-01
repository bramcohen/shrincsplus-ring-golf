import Uniform2752NonceWinnerOverlay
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



def pinnedReads {M : Type} (a₀ : OwnerInputs M) : OwnerInputs M :=
  { a₀ with one := fun _ _ _ => 0, two := fun _ _ _ _ _ => 0 }

abbrev pinnedOffers := offerInputs input (pinnedReads f)
abbrev pinnedBase := orderedData d (pinnedOffers input f)

theorem pinnedBase_ordered :
    orderedData (pinnedBase input d f) (offerInputs input (pinnedReads f)) =
      pinnedBase input d f := rfl

variable (t v : Member F T a D R) (i j : Half)

theorem pinnedReads_eq :
    (pinnedOffers input f).one v = (pinnedOffers input f).one t ∧
    (pinnedOffers input f).two v = (pinnedOffers input f).two t :=
  ⟨rfl,rfl⟩

theorem pinnedPoint_eq :
    (pointAt d (pinnedOffers input f) v).one = (pointAt d (pinnedOffers input f) t).one ∧
    (pointAt d (pinnedOffers input f) v).two = (pointAt d (pinnedOffers input f) t).two :=
  ⟨rfl,rfl⟩

theorem pinnedCacheOffMask
    (seed : (d.row v).seed = (d.row t).seed)
    (start : (pinnedOffers input f).start v = (pinnedOffers input f).start t)
    (higher : (pinnedOffers input f).higher v = (pinnedOffers input f).higher t)
    (off : let G := (directPlan hb Q sites (pinnedBase input d f)).gate t i j
           ∀ q ∈ D, q ∉ freeP G.fams G.Δ G.sk → ordinaryHash v q = ordinaryHash t q) :
    let O := pinnedBase input d f
    O.cache v = O.cache t ∧ O.quarterExam v = O.quarterExam t :=
  cacheOffMask d (pinnedOffers input f) hb Q sites t v i j seed start higher off rfl rfl

theorem pinnedWinnerOffMask (raw : v.val.2.1.1 = t.val.2.1.1)
    (seed : (d.row v).seed = (d.row t).seed)
    (off : ∀ q : ↥D,
      ¬ (directPlan hb Q sites (winnerOrdered input d (pinnedReads f) hb Q)).mask i j D t q →
      MemberTab.tab v q = MemberTab.tab t q) :
    let W := winnerOrdered input d (pinnedReads f) hb Q
    W.cache v = W.cache t ∧ W.quarterExam v = W.quarterExam t :=
  winnerCacheOffMask input d (pinnedReads f) hb Q sites t v i j raw seed rfl rfl off

#print axioms pinnedBase_ordered
#print axioms pinnedReads_eq
#print axioms pinnedPoint_eq
#print axioms pinnedCacheOffMask
#print axioms pinnedWinnerOffMask
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
