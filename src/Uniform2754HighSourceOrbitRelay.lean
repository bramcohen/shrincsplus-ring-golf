import Uniform2754HighSourceOrbitWeighted
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch Rolling
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 18000
set_option linter.constructorNameAsVariable false
attribute [local instance] trails

variable {s : Shape} {f : FrameOf} {k : Fin 3} {t lag : ℕ} {e : Weights}
    (C : Choices s f k t lag e)

variable (L : List Rolling.Step) (H c a d : ℕ)

theorem weightedReplay
    (hits : Wire L H c a d e → Fin C.count → Bucket 3 → ℚ)
    (positive : ∀ w j x,0 ≤ hits w j x)
    (cover : ∀ j x,accepts C j x →
      1 ≤ ∑ w : Wire L H c a d e,hits w j x/orderCount L w.2)
    (bill : ∀ w,∑ j,C.w j*avg (hits w j) ≤
      valueWire L H c a d w * orderCount L w.2) :
    futureSum C ≤ shifted (dualGrid L H c) wholeGrant a d e := by
  refine le_trans (fractional C (valueWire L H c a d)
    (fun w j x => hits w j x/orderCount L w.2) ?_ ?_) (le_of_eq ?_)
  · intro j x
    by_cases h : accepts C j x
    · simpa [Masks.ind,h] using cover j x h
    rw [show Masks.ind (accepts C j x)=0 by simp [Masks.ind,h]]
    exact sum_nonneg fun w _ => div_nonneg (positive w j x) (by positivity)
  · intro w
    have b := (div_le_iff₀ (show (0:ℚ)<orderCount L w.2 by exact_mod_cast orderPos L w.2)).mpr (bill w)
    have move (g : Bucket 3 → ℚ) : avg (fun x => g x / orderCount L w.2) =
        avg g / orderCount L w.2 := by
      unfold avg
      rw [←sum_div,div_right_comm]
    simp_rw [move,←mul_div_assoc,←sum_div]
    exact b
  rw [landingTotal,Fintype.sum_prod_type]
  exact sum_congr rfl fun u _ => trailSum seed35 L (landing H c a d e u)
#print axioms weightedReplay
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
