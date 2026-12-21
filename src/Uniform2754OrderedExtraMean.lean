import Uniform2754OrderedConditionalPrice
namespace Uniform2754.PriceBridge.OrderedReserve.Conditional
open Finset
open scoped Classical
noncomputable section

variable {I X : Type} [DecidableEq I] [Fintype I]

def extra (T : Finset X) (U : I → Finset X) : Option I → Finset X :=
  fun j => j.elim T U

def prepend (z : (I → X) × X) : Option I → X := fun j => j.elim z.2 z.1

theorem extraSum (T : Finset X) (U : I → Finset X) (F : (Option I → X) → ℚ) :
    (∑ z ∈ Fintype.piFinset U ×ˢ T,F (prepend z)) =
      ∑ a ∈ Fintype.piFinset (extra T U),F a := by
  refine sum_bij (fun z _ => prepend z) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro z hz
    obtain ⟨h,t⟩ := mem_product.mp hz
    apply Fintype.mem_piFinset.mpr
    rintro (_|j)
    · exact t
    exact Fintype.mem_piFinset.mp h j
  · intro z _ y _ e
    exact Prod.ext (funext fun j => congrFun e (some j)) (congrFun e none)
  intro a ha
  have h := Fintype.mem_piFinset.mp ha
  refine ⟨(fun i => a (some i),a none),mem_product.mpr
    ⟨Fintype.mem_piFinset.mpr (fun i => h (some i)),h none⟩,?_⟩
  funext j
  cases j <;> rfl

theorem extraMean {T : Finset X} (one : T.Nonempty) (U : I → Finset X)
    (F : (I → X) → ℚ) (G : (Option I → X) → ℚ)
    (step : ∀ z : (I → X) × X, F z.1 ≤ G (prepend z)) :
    mean U F ≤ mean (extra T U) G := by
  have card : ((Fintype.piFinset (extra T U)).card:ℚ) =
      (Fintype.piFinset U).card * (T.card:ℚ) := by
    simpa only [sum_const,nsmul_eq_mul,mul_one,card_product,Nat.cast_mul]
      using (extraSum T U (fun _ => 1)).symm
  have pos : (T.card:ℚ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (card_pos.mpr one))
  rw [mean,mean,card,←extraSum,←mul_div_mul_right _ _ pos]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine le_trans ?_ (sum_le_sum (fun z _ => step z))
  rw [sum_product,sum_mul]
  exact sum_le_sum fun a _ => by
    change F a * (T.card:ℚ) ≤ ∑ _y ∈ T,F a
    rw [sum_const,nsmul_eq_mul,mul_comm]
#print axioms extraMean
end
end Uniform2754.PriceBridge.OrderedReserve.Conditional
