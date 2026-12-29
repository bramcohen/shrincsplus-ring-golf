import Uniform2752InteriorBandJointDot

/-! The reference maxima satisfy both physical path obligations. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Columns.Fanout
open Finset Uniform2752InteriorBandTransport
noncomputable section
set_option autoImplicit false

def shortMax (rs : List (List ℕ)) (g : Bool) (D : ℕ) :=
  (maxdot (paths g) (jointPrices g rs) : ℚ) / D

def longMax (rs : List (List ℕ)) (D n : ℕ) :=
  (maxdot (lagRows n) (sel (rs.getD (n-9) [])) : ℚ) / D

theorem bounds_of_rows {rs : List (List ℕ)} (ok : fullRows rs) (g : Bool) (D : ℕ) :
    Bounds (pricesAt rs D) g (shortMax rs g D) (longMax rs D) where
  short z h c p := by
    rw [joint_dot D ok h c p]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_maxdot _ (row_mem h c p))) (by positivity)
  long n _ z lo hi := by
    have mem : Uniform2752InteriorBandTransport.coeff n z ∈ lagRows n := by
      refine List.mem_map.mpr ⟨z.toNat,List.mem_range.mpr (by omega),?_⟩
      rw [Int.toNat_of_nonneg lo]
    unfold pricesAt
    rw [dot_linear]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_maxdot _ mem)) (by positivity)

theorem early_eq (rs : List (List ℕ)) (g : Bool) (D : ℕ) :
    early (pricesAt rs D) g = (Uniform2752InteriorBandTransport.early g rs : ℚ) / D := by
  cases g <;> simp [early,Uniform2752InteriorBandTransport.early,pricesAt,vector] <;> ring

theorem transport_eq (rs : List (List ℕ)) (g : Bool) (D : ℕ) :
    early (pricesAt rs D) g + shortMax rs g D + ∑ n ∈ Ico 14 20, longMax rs D n =
      (transport g rs : ℚ) / D := by
  rw [early_eq,shift _ 14 6]
  unfold transport shortMax
  rw [sum_scan (fun k => maxdot (lagRows (14+k)) (sel (rs.getD (5+k) []))) 6,
    Nat.cast_add,Nat.cast_add,Nat.cast_sum,add_div,add_div,Finset.sum_div]
  refine congrArg (fun x : ℚ => (Uniform2752InteriorBandTransport.early g rs : ℚ) / D +
    shortMax rs g D + x) ?_
  refine sum_congr rfl fun i _ => ?_
  unfold longMax
  rw [show 14+i-9 = 5+i by omega]

#print axioms bounds_of_rows
#print axioms transport_eq
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Columns.Fanout
