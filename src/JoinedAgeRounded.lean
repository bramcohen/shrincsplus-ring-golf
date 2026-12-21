import JoinedAgeCostEq
import JoinedAgeScale

namespace JoinedAge
open Finset Uniform2754.LightCost

/-- Match the full walk sum against a shortened, upward-rounded packed calculation.
The previous continuation uses a common multiplier `scale` for all its windows. -/
theorem roundedStep (bits D R q k x divisor scale : ℕ) (M : ℕ → ℕ)
    (W : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (F G : ℕ → ℕ → ℕ → ℕ → ℕ)
    (rows : ℕ → ℕ → ℕ) (back : ℕ → ℕ)
    (pos : 0 < divisor)
    (covers : ∀ n, k+x+n ≤ q → ∀ s ≤ k+n, ∀ i < 2, ∀ t < 4, (s = k+n → t = 0) →
      F n i s t ≤ G n i s t * scale)
    (exactCost : ∀ n, k+x+n ≤ q →
      packedCost bits D R q k x n M (rows n) (back n) = costN D R q k x n M W (G n)) :
    (∑ n ∈ range (q+1), costN D R q k x n M W (F n)) ≤
      up (sumN (fun n => packedCost bits D R q k x n M (rows n) (back n))
        (q+1-k-x)) divisor * (divisor * scale) := by
  let raw := fun n => costN D R q k x n M W (F n)
  let priced := fun n => packedCost bits D R q k x n M (rows n) (back n)
  have cut : ∑ n ∈ range (q+1), raw n = ∑ n ∈ range (q+1-k-x), raw n := by
    symm
    apply sum_subset (range_mono (by omega))
    intro n hn hn'
    have lt := mem_range.mp hn
    have ge : ¬ n < q+1-k-x := fun h => hn' (mem_range.mpr h)
    simp only [raw, costN, if_neg (show ¬ k+x+n ≤ q by omega)]
  have le : ∀ n < q+1-k-x, raw n * 1 ≤ priced n * scale := by
    intro n hn
    have ok : k+x+n ≤ q := by omega
    unfold priced
    rw [exactCost n ok]
    exact liftCost D R q k x n M W (F n) (G n) 1 scale (by simpa using covers n)
  have h := up_row le pos
  rw [Nat.mul_one, lightSum, lightSum] at h
  rw [sumN_eq]
  exact cut.trans_le h
where
  lightSum (f : ℕ → ℕ) (n : ℕ) : sumTo f n = ∑ j ∈ range n, f j := by
    induction n with
    | zero => simp [sumTo]
    | succ n ih => rw [sumTo, ih, sum_range_succ]

#print axioms roundedStep
end JoinedAge
