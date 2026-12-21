import Uniform2754ChainRepairGapVectorRows

/-! Retain individual moment degrees in the primary price bound. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset
open scoped Classical
noncomputable section

namespace SheetMass
variable {B : Spot → ℚ} {f : ℕ → ℚ} {c : ℚ}

/-- Coefficient d of X^r times the product of X + B t over the list. -/
def polynomial (B : Spot → ℚ) : List Spot → ℕ → ℕ → ℚ
  | [],r,d => if r=d then 1 else 0
  | a::xs,r,d => polynomial B xs (r+1) d + B a * polynomial B xs r d

theorem polynomialNN (nb : ∀ a, 0 ≤ B a) (xs : List Spot) (r d : ℕ) :
    0 ≤ polynomial B xs r d := by
  induction xs generalizing r with
  | nil => rw [polynomial]; split <;> norm_num
  | cons a xs ih => exact add_nonneg (ih _) (mul_nonneg (nb a) (ih _))

theorem polynomialBound (nb : ∀ a, 0 ≤ B a) (nc : 0 ≤ c) (xs : List Spot)
    (r u d : ℕ) (cap : ∀ b ≤ r, f b ≤ c*(if xs.length+b+u=d then 1 else 0)) :
    reuse B f xs r ≤ c * polynomial B xs (r+u) d := by
  induction xs generalizing r u with
  | nil => simpa only [reuse,polynomial,List.length_nil,zero_add] using cap r le_rfl
  | cons a xs ih =>
    have next (b : ℕ) (h : b ≤ r) :
        f b ≤ c*(if xs.length+b+(u+1)=d then 1 else 0) := by
      rw [show xs.length+b+(u+1)=(a::xs).length+b+u by simp; omega]
      exact cap b h
    rw [reuse,polynomial,mul_add,add_assoc r u 1]
    refine add_le_add ?_ ?_
    · exact ih r (u+1) next
    rw [mul_left_comm c]
    cases r with
    | zero =>
      rw [if_pos rfl,zero_mul]
      exact mul_nonneg (nb a) (mul_nonneg nc (polynomialNN nb _ _ _))
    | succ r =>
      rw [if_neg (Nat.succ_ne_zero _),Nat.succ_sub_one,show r+1+u=r+(u+1) by omega]
      exact mul_le_mul_of_nonneg_left
        (ih r (u+1) fun b h => next b (Nat.le_succ_of_le h)) (nb a)

#print axioms polynomialBound
end SheetMass

namespace Grouped

def moment (a : Shape) (B : Spot → ℚ) (k d : ℕ) :=
  ∑ w ∈ matchesFor a, aliasWeight a w *
    SheetMass.polynomial B (GapEdges.survivors a.marks w) k d

theorem matchedMoment {a : Shape} {B : ℕ → Spot → ℚ} {k : ℕ}
    (nd : a.marks.Nodup) (nb : ∀ u, 0 ≤ B k u) (d : ℕ) :
    matchedPrice a (fun h => if h=d then 1 else 0) B k ≤ moment a (B k) k d := by
  refine sum_le_sum fun w hw => ?_
  have len := survivorCount nd (mem_filter.mp hw).2
  have nn : 0 ≤ aliasWeight a w := by unfold aliasWeight; positivity
  refine SheetMass.polynomialBound nb nn _ k 0 d ?_
  intro b _
  rw [len,add_zero,pairRate]
  refine mul_le_mul_of_nonneg_left ?_ nn
  split
  · exact le_rfl
  split <;> norm_num

#print axioms matchedMoment
end Grouped

namespace Forest
open AnyCut.Grouped
variable {n j : ℕ} {k : Fin 3} {i : Fin 63} {J : Type} (F : Roster n k j i J)

def momentRow (T : Finset Layout) (b : Layout → ℕ → Spot → ℚ) (r d : ℕ) :=
  ∑ s ∈ T, moment (geom F s) (Grouped.ceiling (geom F s) (b s) r) r d

theorem pointMoment {T : Finset Layout} {b : Layout → ℕ → Spot → ℚ}
    (nd : ∀ s ∈ T, s.2.Nodup) (nb : ∀ s ∈ T, ∀ h u, 0 ≤ b s h u) (r d : ℕ) :
    priceRow F (fun h => if h=d then 1 else 0) T b r ≤ momentRow F T b r d := by
  exact sum_le_sum fun s hs => matchedMoment (nd s hs)
    (Grouped.ceilingNN _ (nb s hs) r) d

#print axioms pointMoment
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
