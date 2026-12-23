import RootGamePositions
namespace Short2755.Primary.RootGame
open Windows Coverage Credit RateAudit Finset
noncomputable section
open scoped Classical
set_option exponentiation.threshold 1024

/-! UNTESTED. Union bound on a finite law, without independence: if at most 2^256 failure events each have
probability at most 1/2^395, their union has probability at most 1/2^139. Uses `mono` and `interchange`. -/

variable {I J : Type} [Fintype I] [Fintype J]

/-- UNTESTED. Pointwise: the indicator of a union is at most the sum of the indicators. -/
theorem unionIndicator (E : J → I → Prop) (i : I) :
    (if ∃ j, E j i then (1:ℚ) else 0) ≤ ∑ j, (if E j i then (1:ℚ) else 0) := by
  split
  next hx =>
    obtain ⟨j,hj⟩ := hx
    have h1 : (if E j i then (1:ℚ) else 0) = 1 := if_pos hj
    refine h1.symm.le.trans ?_
    exact single_le_sum (f := fun k => if E k i then (1:ℚ) else 0)
      (fun k _ => by split <;> norm_num) (mem_univ j)
  next => exact sum_nonneg fun k _ => by split <;> norm_num

/-- UNTESTED. Union of at most 2^256 events of probability at most 1/2^395 has probability at most 1/2^139. -/
theorem rareUnion (μ : Law I) (E : J → I → Prop) (hJ : Fintype.card J ≤ 2^256)
    (h : ∀ j, μ.ev (fun i => if E j i then (1:ℚ) else 0) ≤ 1/2^395) :
    μ.ev (fun i => if ∃ j, E j i then (1:ℚ) else 0) ≤ 1/2^139 := by
  refine (mono μ (unionIndicator E)).trans ?_
  rw [interchange μ (fun j i => if E j i then (1:ℚ) else 0)]
  refine (sum_le_sum fun j _ => h j).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  have c : (Fintype.card J : ℚ) ≤ 2^256 := by exact_mod_cast hJ
  calc (Fintype.card J : ℚ) * (1/2^395) ≤ 2^256 * (1/2^395) :=
        mul_le_mul_of_nonneg_right c (by positivity)
    _ = 1/2^139 := by norm_num

#print axioms rareUnion
end
end Short2755.Primary.RootGame
