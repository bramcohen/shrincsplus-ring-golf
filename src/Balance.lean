import Whole
namespace Placement
open Finset

-- For fixed total mass, balanced integer bins minimize the number of
-- ordered equal-bin pairs. The bound holds for any placement.
theorem discrete (b n : ℤ) : 0 ≤ (n-b)*(n-b-1) := by
  rcases le_total n b with h|h
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · by_cases e : n = b
    · simp [e]
    · exact mul_nonneg (by omega) (by omega)

theorem balance {ι : Type} [Fintype ι] (x y : ι → ℤ) (b : ℤ)
    (same : ∑ i, x i = ∑ i, y i)
    (flat : ∀ i, x i = b ∨ x i = b+1) :
    ∑ i, x i * (x i-1) ≤ ∑ i, y i * (y i-1) := by
  have h : ∑ i, (x i * (x i-1) - 2*b*x i) ≤ ∑ i, (y i * (y i-1) - 2*b*y i) := by
    apply sum_le_sum
    intro i _
    rcases flat i with e|e <;> rw [e] <;> nlinarith only [discrete b (y i)]
  simp only [sum_sub_distrib,← mul_sum,same] at h
  linarith only [h]

-- Consecutive raw labels followed by j arbitrary bits give a consecutive
-- interval of packed endpoints. No contact inside the interval while
-- its length fits in the ring, even if it straddles zero.
theorem interval (a x y : ℕ) (hx : x < 2049) (hy : y < 2049)
    (e : (a+x)%2049 = (a+y)%2049) : x = y := by omega

theorem contiguous (a n t p q u v : ℕ) (len : n*t ≤ 2049)
    (hp : p < n) (hq : q < n) (hu : u < t) (hv : v < t)
    (e : ((a+p)*t+u)%2049 = ((a+q)*t+v)%2049) : p = q ∧ u = v := by
  have h (i w : ℕ) (hi : i < n) (hw : w < t) : i*t+w < 2049 := by
    have := Nat.mul_le_mul_right t hi
    rw [Nat.succ_mul] at this
    omega
  rw [add_mul,add_mul,add_assoc,add_assoc] at e
  have z := interval _ _ _ (h p u hp hu) (h q v hq hv) e
  have imp (i j : ℕ) (ij : i < j) : i*t+t ≤ j*t := by
    simpa [Nat.succ_mul] using Nat.mul_le_mul_right t ij
  rcases lt_trichotomy p q with l|l|l
  · have := imp _ _ l; omega
  · subst q; omega
  · have := imp _ _ l; omega

-- When the j suffix bits form an integer below 2049, two routes that
-- start together and finish together must use exactly the same suffix.
theorem suffix (p q t u v : ℕ) (start : p%2049=q%2049)
    (ht : t ≤ 2049) (hu : u < t) (hv : v < t)
    (finish : (p*t+u)%2049=(q*t+v)%2049) : u = v := by
  have eq : p*t%2049=q*t%2049 := by
    rw [Nat.mul_mod p, Nat.mul_mod q, start]
  omega
#print axioms balance
#print axioms contiguous
#print axioms suffix
end Placement
