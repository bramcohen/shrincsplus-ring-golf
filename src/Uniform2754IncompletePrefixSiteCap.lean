import Uniform2754IncompletePrefixFollow
import Uniform2754IncompletePrefixScalarPrice
import Uniform2754IncompletePrefixDegreePrice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
namespace Stem
variable {h : ℕ} {s : Finset Spot}

def siteShape (d : ↥(Layout.catalog j k L q)) (h : ℕ) : Grouped.Shape :=
  ⟨h,L,d.val.start,d.val.marks.map SheetMass.bare⟩

theorem siteCap (d : ↥(Layout.catalog j k L q)) (sub : s ⊆ slotsHere L h)
    (b : ℕ → Spot → ℚ) (i : Fin q) (own : i ∈ (plain d).old) :
    ∑ z ∈ s, flat d i z ≤ Grouped.ceiling (siteShape d h) b s.card (lastSpot d i) := by
  exact (sum_le_sum fun z _ => flatFollow d i own z).trans
    (Grouped.topSites (a := siteShape d h) b sub (lastSpot d i))

theorem scalarCeiling (d : ↥(Layout.catalog j k L q)) (sub : s ⊆ slotsHere L h)
    (b : ℕ → Spot → ℚ) (nn : ∀ c z, 0 ≤ b c z) (p a : ℚ)
    (top : (1/2:ℚ)^(Layout.plan d).pattern.bits *
      (((plain d).old.map (lastSpot d)).map
        fun u => p + Grouped.ceiling (siteShape d h) b s.card u).prod ≤ a) :
    Layout.ScalarPrice d s p a := by
  refine ⟨fun i => Grouped.ceiling (siteShape d h) b s.card (lastSpot d i),
    fun _ => Grouped.ceilingNN _ nn _ _,siteCap d sub b,?_⟩
  simpa only [List.map_map,Function.comp_def] using top

theorem degreeCeiling (d : ↥(Layout.catalog j k L q)) (sub : s ⊆ slotsHere L h)
    (b : ℕ → Spot → ℚ) (nn : ∀ c z, 0 ≤ b c z) (w : ℕ → ℚ)
    (top : ∀ e ∈ range (q+1-s.card), (1/2:ℚ)^(Layout.plan d).pattern.bits *
      SheetMass.reuse (Grouped.ceiling (siteShape d h) b s.card)
        (degreeBasis s.card (Layout.plan d).pattern.degree e)
        ((plain d).old.map (lastSpot d)) s.card ≤ w e) :
    Layout.DegreePrice d s w :=
  ⟨lastSpot d,_,Grouped.ceilingNN _ nn _,siteCap d sub b,top⟩

#print axioms scalarCeiling
#print axioms degreeCeiling
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
