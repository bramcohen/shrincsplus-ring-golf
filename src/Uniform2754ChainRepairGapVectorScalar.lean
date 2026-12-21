import Uniform2754ChainRepairGapVectorEdges
import Uniform2754ChainRepairGapVectorRows
import Uniform2754ChainRepairGapVectorTrails

/-! Pay a vector of point fees from scalar trail certificates. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset
open scoped Classical
noncomputable section

namespace Grouped
def baseFee (h : ℕ) (p : ℚ) (u : Spot) :=
  singleFee (fun _ => p) u * 2^Plan.depthPenalty h u

theorem carriedBound {a : Shape} (nd : a.marks.Nodup) {p : ℚ} (hp : 0 ≤ p) :
    carried a (fun d => p^d) ≤ (a.marks.map (baseFee a.h p)).prod := by
  have flat (xs : List Spot) : (xs.map fun _ => p).prod = p^xs.length := by
    induction xs with
    | nil => simp
    | cons _ _ ih => simp only [List.map_cons,List.prod_cons,List.length_cons,ih,pow_succ']
  have scale (xs : List Spot) :
      (xs.map (baseFee a.h p)).prod =
        (xs.map (singleFee (fun _ => p))).prod * 2^(xs.map (Plan.depthPenalty a.h)).sum := by
    induction xs with
    | nil => simp
    | cons u xs ih =>
      rw [List.map_cons,List.prod_cons,ih,List.map_cons,List.prod_cons,List.map_cons,List.sum_cons,
        pow_add,baseFee]
      ring
  rw [scale,carried,← sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by unfold penalty; positivity)
  refine le_trans ?_ (scalarMatches nd (P := fun _ => p) fun _ => hp)
  apply le_of_eq
  refine sum_congr rfl fun w hw => ?_
  rw [flat,survivorCount nd (mem_filter.mp hw).2]
  simp only [aliasWeight,pairRate,Nat.zero_le,if_true,add_zero]

end Grouped

namespace Forest
open Walk AnyCut.Grouped
variable {n j : ℕ} {k : Fin 3} {i : Fin 63} {J : Type} (F : Roster n k j i J)
    {T : Finset Layout} {b : ℤ → ℕ → Spot → ℚ} {p z q : ℚ}

def rowFee (b : ℤ → ℕ → Spot → ℚ) (r : ℕ) (p z : ℚ) (y : ℤ) :=
  Grouped.singleFee fun u => p+z*Grouped.ceiling (geom F (y,[])) (b y) r u

theorem flagRowBound (book : TrailBook n i T) (r : ℕ)
    (nb : ∀ y h u, 0 ≤ b y h u) (hp : 0 ≤ p) (hz : 0 ≤ z)
    (bill : DailyBound i (rowFee F b r p z) q) :
    flagRow F T (fun s => b s.1) r p z ≤ q := by
  refine le_trans ?_ (book.bound bill)
  refine sum_le_sum fun s hs => ?_
  exact scalarMatches (a := geom F s) (book.distinct s hs) (P := fun u =>
    p+z*Grouped.ceiling (geom F s) (b s.1) r u)
    (fun _ => add_nonneg hp (mul_nonneg hz (ceilingNN _ (nb s.1) r _)))

theorem pointBound (book : TrailBook n i T) (r d : ℕ)
    (nb : ∀ y h u, 0 ≤ b y h u) (hp : 0 < p) (hz : 0 < z) (uz : z ≤ 1)
    (bill : DailyBound i (rowFee F b r p z) q) :
    priceRow F (fun h => if h=d then 1 else 0) T (fun s => b s.1) r ≤
      (if r ≤ d then 1/p^d else 0)*p^r*q/z^r := by
  refine (priceRowPoint F r d book.distinct (fun s _ => nb s.1) hp hz uz).trans ?_
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (flagRowBound F book r nb hp.le hz.le bill) ?_) (pow_nonneg hz.le _)
  split <;> positivity

theorem firstBound (book : TrailBook n i T) (d : ℕ) (hp : 0 < p)
    (bill : DailyBound i (fun _ => Grouped.baseFee F.w.depth p) q) :
    firstPrice F (fun h => if h=d then 1 else 0) T ≤ (1/p^d)*q := by
  refine (firstPriceCap F T (c := 1/p^d) (p := p) ?_).trans ?_
  · intro h
    split
    · subst h
      rw [div_mul_cancel₀ _ (pow_pos hp d).ne']
    positivity
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (book.bound bill)) (by positivity)
  exact sum_le_sum fun s hs => carriedBound (a := geom F s) (book.distinct s hs) hp.le

#print axioms pointBound
#print axioms firstBound
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
