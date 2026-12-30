import Uniform2752ReaderPhysicalFill

/-! ReaderPlacementDesign2752 §4 and ReaderMixture §5. Work on a
fixed part of the physical partition, with all source weights retained.
The transport on that same draw remains an explicit hypothesis. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical
open ShrincsGolf
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.Alias29.External.Projection (frame DigTab)
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2754.Compiler.Tape.ReaderService
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 18000
attribute [local irreducible] frame
open Alias29.U2752.Coupled (Cells fillFree)
open scoped ENNReal

namespace Data
variable {sz : Sizes} {V : Type} (d : Data sz V) (p : SitePlan sz)
    (H : DigTab) (o : Message → Lookup) (sk : SecretKey) (I : Query → BitVec 256)
    {Ω : Type} [Fintype Ω] (μ : Ω → ℝ≥0∞) (T : Ω → Query → BitVec 256)

abbrev Words := Cells (d.free p H o sk) → BitVec 256

/-- The weights can be unnormalized. The right hand side uses the
total mass of this part, and its own number of free coordinates. -/
structure SameDraw : Prop where
  records : ∀ i, d.Installed p H o sk I (T i)
  transport : ∀ f : d.Words p H o sk → ℝ≥0∞,
    ∑ i, μ i * f (fun c => T i c.val) =
      ∑ w, ((∑ i, μ i) / Fintype.card (d.Words p H o sk)) * f w

theorem same_draw_read (a : d.SameDraw p H o sk I μ T) (f : (Query → BitVec 256) → ℝ≥0∞) :
    ∑ i, μ i * f (T i) =
      ∑ w : d.Words p H o sk, ((∑ i, μ i) / Fintype.card (d.Words p H o sk)) *
        f (fillFree (d.outside p H o sk I) w) := by
  refine Eq.trans ?_ (a.transport (fun w => f (fillFree (d.outside p H o sk I) w)))
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun t => μ i * f t) (d.installed_read p H o sk I (T i) (a.records i))

end Data
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical
