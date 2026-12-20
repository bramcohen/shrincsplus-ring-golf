import Uniform2754IncompletePrefixSideReplay
import Uniform2754IncompletePrefixSurvivor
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
namespace Stem.Layout

theorem trailFilter (f : Spot → ℚ) (hf : ∀ z, 1 ≤ f z) (b : Spot → Bool)
    (l : List Spot) : trailCost f (l.filter b) ≤ trailCost f l := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    have nn := trailNN f (fun z => zero_le_one.trans (hf z)) l
    rw [List.filter_cons]
    split
    · simpa only [trailCost,List.map_cons,List.prod_cons] using
        mul_le_mul_of_nonneg_left ih (zero_le_one.trans (hf a))
    refine ih.trans ?_
    simpa only [trailCost,List.map_cons,List.prod_cons,one_mul] using
      mul_le_mul_of_nonneg_right (hf a) nn

theorem bonusBound (f : Spot → ℚ) (hf : ∀ z, 1 ≤ f z)
    {o : Outline} {l : List Spot} {s : Finset Spot}
    (h : (finalSpots o).Perm (GapEdges.survivors l s)) :
    trailCost f (finalSpots o) ≤ trailCost f l := by
  unfold trailCost
  rw [(h.map f).prod_eq]
  exact trailFilter f hf _ l

#print axioms bonusBound
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
