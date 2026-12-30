import Alias29IntegerRun
import Alias29ContactsGuardTerms
import Alias29ExternalEvent
import Alias29HeaderBill
import Alias29HeaderUniform
import Alias29Normalize
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29.Integer
noncomputable section
set_option maxHeartbeats 3600000
def dyad (z : ℕ) := (z:ℚ)/S
theorem ceilUpper (x y : ℕ) (hy : 0 < y) :
    (x:ℚ)/y ≤ ↑(_root_.Alias29.Integer.ceil x y) := by
  rw [div_le_iff₀ (by exact_mod_cast hy : (0:ℚ)<y)]
  norm_cast
  unfold _root_.Alias29.Integer.ceil
  have h := Nat.mod_add_div (x+(y-1)) y
  have h' := Nat.mod_lt (x+(y-1)) hy
  rw [Nat.mul_comm _ y]
  omega
theorem dyadUp (x y : ℕ) (hy : 0 < y) :
    (x:ℚ)/y ≤ dyad (_root_.Alias29.Integer.ceil (x*S) y) := by
  have hs : (0:ℚ)<S := by unfold S; positivity
  rw [dyad,le_div_iff₀ hs,div_mul_eq_mul_div,← Nat.cast_mul]
  exact ceilUpper _ _ hy
def normalizedPoint (k M D T N r : ℕ) :=
  if r=0 ∨ k=0 then (M:ℚ)/T else quote ((M:ℚ)/T) ((D:ℚ)/(N*2^r*T)) 1
theorem pointUpper (k M D T N r : ℕ) (ht : 0<T) (hn : 0<N) :
    normalizedPoint k M D T N r ≤ dyad (_root_.Alias29.Integer.point k M D T N r) := by
  have hT : (0:ℚ)<T := by exact_mod_cast ht
  have hN : (0:ℚ)<N := by exact_mod_cast hn
  unfold normalizedPoint _root_.Alias29.Integer.point
  dsimp only
  by_cases h : r=0 ∨ k=0
  · rw [if_pos h,if_pos h]
    exact dyadUp M T ht
  rw [if_neg h,if_neg h]
  have hm : 0 ≤ (M:ℚ)/T := by positivity
  have hd : 0 ≤ (D:ℚ)/(N*2^r*T) := by positivity
  split
  · refine (quoteMin hm hd (by norm_num : (0:ℚ) ≤ 1) (le_refl 1)).trans ?_
    simpa using dyadUp D (N*2^r*T) (by positivity)
  · rename_i h
    have hd' : 0 < D := by omega
    have hD : (0:ℚ)<D := by exact_mod_cast hd'
    have hq : (M:ℚ)*N*2^r < 2*D := by exact_mod_cast lt_of_not_ge h
    have hy : (M:ℚ)*N*2^r/(2*D) ≤ 1 := (div_le_one (by positivity)).mpr hq.le
    refine (quoteMin hm hd (by norm_num : (0:ℚ) ≤ 1) hy).trans ?_
    refine le_trans (le_of_eq ?_) (dyadUp ((4*D-M*N*2^r)*M) (4*D*T) (by positivity))
    rw [Nat.cast_mul,Nat.cast_sub (by omega : M*N*2^r ≤ 4*D)]
    push_cast
    field_simp
    ring
#print axioms pointUpper
end
end Short2755.Primary.RootGame.Alias29.Reentry
