import Uniform2752InteriorBandLevelRatio

/-! The first non-increasing step certifies the maximum of
the saturated tail. Comparisons use integers throughout. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small
set_option autoImplicit false

theorem stays {k i z N : ℕ} (stop : ratioNum k i z ≤ ratioDen N z) :
    ratioNum k i (z+1) ≤ ratioDen N (z+1) := by
  have e : (i+(z+1)+1)*(z+1) ≤ (i+z+1)*(z+1+1) := by nlinarith
  apply Nat.le_of_mul_le_mul_right _ (show 0 < z+1 by omega)
  calc
    _ = (i+(z+1)+1)*(z+1)*(k-(z+1))*1024 := by unfold ratioNum; ring
    _ ≤ (i+z+1)*(z+1+1)*(k-z)*1024 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul e (by omega))
    _ = ratioNum k i z * (z+1+1) := by unfold ratioNum; ring
    _ ≤ ratioDen N z * (z+1+1) := Nat.mul_le_mul_right _ stop
    _ = _ := by unfold ratioDen; ring

theorem compare_step (R m k N c i z : ℕ) :
    (ratioNum k i z ≤ ratioDen N z →
      levelValue R m k N c i (z+1) ≤ levelValue R m k N c i z) ∧
    (ratioDen N z ≤ ratioNum k i z →
      levelValue R m k N c i z ≤ levelValue R m k N c i (z+1)) := by
  have p : (0:ℚ) < ratioDen N z := by
    have h : 0 < divisor N := lt_of_lt_of_le (by decide : 0 < 1) (le_max_left _ _)
    unfold ratioDen
    positivity
  have nn : 0 ≤ levelValue R m k N c i z := by unfold levelValue; positivity
  constructor <;> intro h <;> apply (mul_le_mul_iff_left₀ p).mp <;>
    rw [ratio_step] <;> exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) nn

theorem peak_bound (R m k N c i a b : ℕ)
    (before : ∀ j, a ≤ j → j < b → ratioDen N j ≤ ratioNum k i j)
    (stop : ratioNum k i b ≤ ratioDen N b)
    (z : ℕ) (lo : a ≤ z) : levelValue R m k N c i z ≤ levelValue R m k N c i b := by
  rcases le_total z b with le|le
  · clear stop
    induction b,le using Nat.le_induction with
    | base => exact le_rfl
    | succ b hb ih =>
      exact (ih fun j hj lt => before _ hj (by omega)).trans
        ((compare_step R m k N c i _).2 (before b (by omega) (by omega)))
  have down (j : ℕ) (hj : b ≤ j) : ratioNum k i j ≤ ratioDen N j := by
    induction j,hj using Nat.le_induction with
    | base => exact stop
    | succ j _ ih => exact stays ih
  clear lo
  induction z,le using Nat.le_induction with
  | base => exact le_rfl
  | succ z hz ih => exact ((compare_step R m k N c i z).1 (down z hz)).trans ih

#print axioms peak_bound
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small
