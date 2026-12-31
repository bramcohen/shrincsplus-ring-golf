import Uniform2754ChainRadiusProofJointShiftLightTotal
import Uniform2754LightWalkFees
import Uniform2754LightMask
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint


set_option exponentiation.threshold 1500000



open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2600000


open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open PhysicalSum.ChainRim.Temperature (Current)


namespace Reuse
open Forward
local notation "Evt" => Fin 11 → Marked → ℚ
local notation "MaxEvt" => Fin 11 → ℕ → ℚ



open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open LeanBridge (binding replayAt replayUpper)


open Paired.Duty.Numeric







open _root_.AgeWords


open Paired.RapidRank


namespace Later
/-- UNTESTED.  A sum over a finite union indexed by `S` whose pieces are told apart by the coordinate `φ`
is the iterated sum. -/
theorem sum_biUnion_of_fiber {ι κ : Type} [DecidableEq κ] (S : Finset ι) (T : ι → Finset κ) (φ : κ → ι)
    (hφ : ∀ a ∈ S, ∀ m ∈ T a, φ m = a) (f : κ → ℕ) :
    ∑ m ∈ S.biUnion T, f m = ∑ a ∈ S, ∑ m ∈ T a, f m :=
  sum_biUnion fun a ha b hb hab => disjoint_left.mpr fun m h1 h2 =>
    hab ((hφ a ha m h1).symm.trans (hφ b hb m h2))

/-- UNTESTED.  A sum over the marked states of `allMarked q` as the seven nested sums over their
seven fields (lit, one, two, three counts and the three tags). -/
theorem sum_allMarked_nest (q : ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) :
    ∑ s ∈ allMarked q, F s.base.lit s.base.one s.base.two s.base.three s.one s.two s.three =
      ∑ k ∈ range (q+1), ∑ i ∈ range (q-k+1), ∑ g ∈ range (q-k-i+1), ∑ c ∈ range (q-k-i-g+1),
        ∑ f ∈ range (min i 1+1), ∑ G ∈ range (min g 1+1), ∑ C ∈ range (min c 1+1),
          F k i g c f G C := by
  unfold allMarked
  refine (sum_biUnion_of_fiber _ _ (fun m : Marked => m.base.lit) ?_ _).trans ?_
  · intro a _ m hm
    simp only [mem_biUnion, mem_image, mem_range] at hm
    obtain ⟨i, -, g, -, c, -, f, -, G, -, C, -, rfl⟩ := hm
    rfl
  refine sum_congr rfl fun k _ => ?_
  refine (sum_biUnion_of_fiber _ _ (fun m : Marked => m.base.one) ?_ _).trans ?_
  · intro a _ m hm
    simp only [mem_biUnion, mem_image, mem_range] at hm
    obtain ⟨g, -, c, -, f, -, G, -, C, -, rfl⟩ := hm
    rfl
  refine sum_congr rfl fun i _ => ?_
  refine (sum_biUnion_of_fiber _ _ (fun m : Marked => m.base.two) ?_ _).trans ?_
  · intro a _ m hm
    simp only [mem_biUnion, mem_image, mem_range] at hm
    obtain ⟨c, -, f, -, G, -, C, -, rfl⟩ := hm
    rfl
  refine sum_congr rfl fun g _ => ?_
  refine (sum_biUnion_of_fiber _ _ (fun m : Marked => m.base.three) ?_ _).trans ?_
  · intro a _ m hm
    simp only [mem_biUnion, mem_image, mem_range] at hm
    obtain ⟨f, -, G, -, C, -, rfl⟩ := hm
    rfl
  refine sum_congr rfl fun c _ => ?_
  refine (sum_biUnion_of_fiber _ _ (fun m : Marked => m.one) ?_ _).trans ?_
  · intro a _ m hm
    simp only [mem_biUnion, mem_image, mem_range] at hm
    obtain ⟨G, -, C, -, rfl⟩ := hm
    rfl
  refine sum_congr rfl fun f _ => ?_
  refine (sum_biUnion_of_fiber _ _ (fun m : Marked => m.two) ?_ _).trans ?_
  · intro a _ m hm
    simp only [mem_image, mem_range] at hm
    obtain ⟨C, -, rfl⟩ := hm
    rfl
  refine sum_congr rfl fun G _ => ?_
  refine (sum_image fun a _ b _ h => ?_).trans rfl
  simpa only [Marked.mk.injEq, Counts.mk.injEq, eq_self_iff_true, and_true, true_and] using h

/-- UNTESTED.  The number of tag values of a count: one when the count is zero, two otherwise. -/
theorem tagRange (i : ℕ) : min i 1 + 1 = if i == 0 then 1 else 2 := by
  by_cases h : i = 0 <;> simp [h] <;> omega

/-- UNTESTED.  The sum over `allMarked 7` in the nested `_root_.Uniform2754.LightCost.sumTo` form of the q7 wave: the counts
`k + x + y + z <= 7` and one tag per nonzero count.  The terms are the fields
`(lit, one, two, three, tag one, tag two, tag three)` of the marked state. -/
theorem sum_allMarked_seven (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) :
    ∑ s ∈ allMarked 7, F s.base.lit s.base.one s.base.two s.base.three s.one s.two s.three =
      _root_.Uniform2754.LightCost.sumTo (fun k => _root_.Uniform2754.LightCost.sumTo (fun x => _root_.Uniform2754.LightCost.sumTo (fun y => _root_.Uniform2754.LightCost.sumTo (fun z =>
        _root_.Uniform2754.LightCost.sumTo (fun a => _root_.Uniform2754.LightCost.sumTo (fun b => _root_.Uniform2754.LightCost.sumTo (fun t => F k x y z a b t)
          (if z == 0 then 1 else 2)) (if y == 0 then 1 else 2)) (if x == 0 then 1 else 2))
        (8-k-x-y)) (8-k-x)) (8-k)) 8 := by
  rw [sum_allMarked_nest, _root_.Uniform2754.LightCost.sumTo_eq_range]
  refine sum_congr (by rfl) fun k hk => ?_
  have hk' := mem_range.mp hk
  rw [_root_.Uniform2754.LightCost.sumTo_eq_range, show 7-k+1 = 8-k by omega]
  refine sum_congr rfl fun x hx => ?_
  have hx' := mem_range.mp hx
  rw [_root_.Uniform2754.LightCost.sumTo_eq_range, show 7-k-x+1 = 8-k-x by omega]
  refine sum_congr rfl fun y hy => ?_
  have hy' := mem_range.mp hy
  rw [_root_.Uniform2754.LightCost.sumTo_eq_range, show 7-k-x-y+1 = 8-k-x-y by omega]
  refine sum_congr rfl fun z hz => ?_
  rw [_root_.Uniform2754.LightCost.sumTo_eq_range, tagRange x]
  refine sum_congr rfl fun a ha => ?_
  rw [_root_.Uniform2754.LightCost.sumTo_eq_range, tagRange y]
  refine sum_congr rfl fun b hb => ?_
  rw [_root_.Uniform2754.LightCost.sumTo_eq_range, tagRange z]

#print axioms sum_biUnion_of_fiber
#print axioms sum_allMarked_nest
#print axioms tagRange
#print axioms sum_allMarked_seven
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
