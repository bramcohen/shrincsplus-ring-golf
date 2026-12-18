import Uniform2754ChainScalarProofProject
namespace Uniform2754.ChainScalarProof
open Short2755.Primary.RootGame.Alias29.Reentry.Partial Finset
open _root_.Alias29
set_option maxHeartbeats 750000
set_option maxRecDepth 2200
noncomputable section

def bands (R : Rates) (k n : ℕ) :=
  ∑ j ∈ range (n+1-k),pair R k j (n-k-j)

theorem bandsEq (R : Rates) (k N : ℕ) :
    (∑ n ∈ range N, bands R k n) =
      ∑ j ∈ range (N-k), ∑ l ∈ range (N-k-j), pair R k j l := by
  have hz (n : ℕ) (h : n < k) : bands R k n = 0 := by
    simp [bands, show n+1-k=0 by omega]
  by_cases h : N ≤ k
  · rw [Nat.sub_eq_zero_of_le h,range_zero,sum_empty]
    exact sum_eq_zero fun n hn => hz n (lt_of_lt_of_le (mem_range.mp hn) h)
  rw [←triangular (N-k) (pair R k)]
  conv_lhs => rw [show N = k+(N-k) by omega,sum_range_add,sum_eq_zero (fun n hn => hz n (mem_range.mp hn)),zero_add]
  apply sum_congr rfl
  intro i _
  rw [bands,show k+i+1-k=i+1 by omega,show k+i-k=i by omega]

def physical : Table := fun k h => table8 k h / h.factorial

theorem projectPhysical {D : Rows} (a : Good D) (w : Realizes D) :
    Project physical (discounts D) := by
  intro k hk
  refine le_trans ?_ ((bothCost a (78-k) k (by omega)).trans ?_)
  · apply le_of_eq
    unfold value
    refine congrArg (eg x k * ·) ?_
    apply sum_congr rfl
    intro h _
    rw [physical,physicalFactor w,eg]
    ring
  rw [←bandsEq,show 78=11+67 by decide,sum_range_add,bandsEq]
  apply le_of_eq
  refine congrArg₂ (· + ·) ?_ ?_
  · apply sum_congr rfl
    intro j _
    rw [show 11-k-j=11-(k+j) by omega]
  apply sum_congr rfl
  intro n _
  rw [Nat.add_comm 11]
  rfl

theorem physicalEnd {D : Rows} (a : Good D) (w : Realizes D)
    (u : Upper (discounts D)) (q : Quoted (discounts D) coeff) :
    ∀ n ≤ 77, price physical n < 1/2^25 := by
  refine endReview ?_ (projectPhysical a w) u q exactKernel
  intro k h _
  rw [physical,physicalFactor w]
  exact div_nonneg (wordNN a (wordNN a terminalNN) ..) (Nat.cast_nonneg _)
#print axioms physicalEnd
end
end Uniform2754.ChainScalarProof
