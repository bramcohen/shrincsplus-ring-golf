import Uniform2754OutsideTripleParityCharge
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Parity
open Finset Contacts
noncomputable section

/-- The full extra allowance avoids a conditional turn comparison. -/
theorem fullExtra {n : ℕ} (small : n ≤ 28) (a : ℚ)
    (ha : a ≤ ((n-3:ℕ):ℚ)*4/4096) : a ≤ 25/1024 := by
  have e : ((n-3:ℕ):ℚ) ≤ 25 := by exact_mod_cast (by omega : n-3 ≤ 25)
  linarith only [ha,e]

/-- Compare continuation masses directly, without dividing by either mass.
The resulting estimate can be iterated after summing over the other turns. -/
theorem skew {x y a b : ℚ}
    (hx : x ≤ 24274/1000000*a) (hy : y ≤ 1144/1000000*b)
    (hb : 0 ≤ b) (balance : 3*a ≤ 5*b) :
    x+y ≤ 1/64*(a+b) := by
  linarith only [hx,hy,hb,balance]

theorem pooledSkew {ι : Type} (s : Finset ι) (x y a b : ι → ℚ)
    (hx : ∀ i ∈ s, x i ≤ 24274/1000000*a i)
    (hy : ∀ i ∈ s, y i ≤ 1144/1000000*b i)
    (hb : 0 ≤ ∑ i ∈ s,b i) (balance : 3*(∑ i ∈ s,a i) ≤ 5*(∑ i ∈ s,b i)) :
    ∑ i ∈ s,(x i+y i) ≤ 1/64*∑ i ∈ s,(a i+b i) := by
  rw [sum_add_distrib,sum_add_distrib]
  apply skew _ _ hb balance
  · rw [mul_sum]; exact sum_le_sum hx
  rw [mul_sum]; exact sum_le_sum hy

#print axioms pooledSkew
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Parity
