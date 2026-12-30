import ReaderMeasureGateFree2752
import ReaderMeasureLayers2752

/-! Free words in a placed class are precisely its displaced complement.
See ReaderMeasureSpace2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical.Data
open ShrincsGolf
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.Alias29.External.Projection (DigTab)
open Uniform2754.Compiler.Tape.ReaderService
open Uniform2752.Reader.PlaceLayers
open Uniform2752.Reader.Prep.Measure.Chain (Table)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 27000
attribute [local irreducible] allTrees total

variable {sz : Sizes} {V : Type} (d : Data sz V) (p : SitePlan sz)
    (H : DigTab) (o : Message → Lookup) (sk : SecretKey) (x : Table)

theorem moved_free_at (column : SecretKey) (k : ℕ) (hk : k < total)
    (domain : ∀ q, cls q = some k → d.domain.chain q)
    (physical : ∀ q, cls q = some k → (d.U.phys q ↔
      q = (allSched sk).tp k ((allSched sk).placeUpTo total x)))
    (q : Query) (hq : cls q = some k) :
    (allSched sk).permutation x q ∈ d.free p H o column ↔ q ≠ (allSched sk).d0 k := by
  have h : (allSched sk).cls q = some k := by rw [allSched_cls,hq]
  have moved : cls ((allSched sk).permutation x q) = some k := by
    rw [← allSched_cls sk]
    change (allSched sk).cls ((allSched sk).move x q) = some k
    rw [(allSched sk).move_on x k hk q h]
    exact (allSched sk).turn_class x k hk q h
  rw [d.free_chain p H o column (domain _ moved),physical _ moved]
  exact (allSched sk).complement x k hk q

theorem moved_free (k : ℕ) (hk : k < total)
    (domain : ∀ q, cls q = some k → d.domain.chain q)
    (physical : ∀ q, cls q = some k → (d.U.phys q ↔
      q = (allSched sk).tp k ((allSched sk).placeUpTo total x)))
    (q : Query) (hq : cls q = some k) :
    (allSched sk).permutation x q ∈ d.free p H o sk ↔ q ≠ (allSched sk).d0 k :=
  d.moved_free_at p H o sk x sk k hk domain physical q hq

#print axioms moved_free_at
#print axioms moved_free
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical.Data
