import Uniform2754OutsideTripleParity
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Parity
open Finset Contacts
noncomputable section
set_option maxHeartbeats 1200000

def grant (n : ℕ) : ℚ := (1+1/64)^n - 1

theorem grantLower (n : ℕ) : (n:ℚ)/64 ≤ grant n := by
  have h := one_add_mul_le_pow (by norm_num : (-2:ℚ) ≤ 1/64) n
  unfold grant
  linarith only [h]

/-- An additional site and prescribed bit, with at most four units per
surviving label, when one target direction is forced. -/
theorem standalone {n : ℕ} (small : n ≤ 28) (a : ℚ)
    (ha : a ≤ ((n-3:ℕ):ℚ)*4/4096) : (a+0)/2 ≤ grant 1 := by
  have e : ((n-3:ℕ):ℚ) ≤ 25 := by exact_mod_cast (by omega : n-3 ≤ 25)
  unfold grant
  norm_num
  linarith

/-- Pay one of the alternative near and far charges on each adjacent
turn edge. Several offers on the edge give a sum, not independent bits. -/
theorem priced {n : ℕ} (paid : (Fin (n+1) → Bool) → ℚ)
    (skip same flip : Fin n → ℚ) (d : Fin n → ℕ)
    (nonneg : ∀ i, 0 ≤ skip i ∧ 0 ≤ same i ∧ 0 ≤ flip i)
    (side : ∀ i,same i + flip i ≤ d i * ((24274+1144:ℚ)/1000000))
    (bound : ∀ x, paid x ≤ ∏ i,(skip i + if (encode x).2 i then same i else flip i)) :
    avg paid ≤ ∏ i,(skip i + grant (d i)) := by
  apply (cover paid skip same flip bound).trans
  apply prod_le_prod
  · intro i _
    obtain ⟨a,b,c⟩ := nonneg i
    positivity
  intro i _
  apply add_le_add le_rfl
  exact le_trans (by linarith only [side i,Nat.cast_nonneg (α:=ℚ) (d i)]) (grantLower _)

#print axioms standalone
#print axioms priced
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Parity
