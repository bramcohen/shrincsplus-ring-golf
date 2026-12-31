import MomentKeyMass
namespace Short2755.Primary.RootGame.CellChoice.Build.Weak
open Windows RateAudit Finset FitsCert Distinct HighTail
open _root_.Short2755.Primary.Grid.Join.Measure
open KeyTail
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000
def ratio : ℚ := Z / (Second.Zw : ℚ)
theorem ratioOne : 1 ≤ ratio := by decide +kernel

theorem unit (f : ℕ → ℚ) (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) {p : ℚ} (hp : 0 ≤ p)
    (hu : p ≤ 1) (n i : ℕ) : 0 ≤ single p f n i ∧ single p f n i ≤ 1 := by
  induction n generalizing i with
  | zero => exact hf i
  | succ n ih =>
    rw [single]
    have a := sub_nonneg.mpr hu
    exact ⟨add_nonneg (mul_nonneg a (ih i).1) (mul_nonneg hp (ih _).1),
      (add_le_add (mul_le_mul_of_nonneg_left (ih i).2 a)
        (mul_le_mul_of_nonneg_left (ih _).2 hp)).trans_eq (by ring)⟩

-- Spend one likelihood factor on each hit, and charge the d-th hit in full.
theorem changeRate (f : ℕ → ℚ) (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1)
    {p t : ℚ} (ht : 0 ≤ t) (le : t ≤ p) (hu : p ≤ 1) (bound : p ≤ ratio*t)
    (n i d : ℕ) :
    single p f n i ≤ ratio^(d-1) * single t f n i + n.choose d * p^d := by
  have r := ratioOne
  have rp : 0 ≤ ratio := le_trans zero_le_one r
  have hp := ht.trans le
  have ht' := le.trans hu
  induction n generalizing i d with
  | zero =>
    have u := mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=d-1) r) (hf i).1
    rw [one_mul] at u
    exact u.trans (le_add_of_nonneg_right (by positivity))
  | succ n ih =>
    cases d with
    | zero =>
      have a := (unit f hf ht ht' (n+1) i).1
      simpa using (unit f hf hp hu (n+1) i).2.trans (le_add_of_nonneg_left a)
    | succ d =>
      rw [single,single,Nat.choose_succ_succ,Nat.cast_add,Nat.succ_sub_one]
      have x := mul_le_mul_of_nonneg_left (ih i (d+1)) (sub_nonneg.mpr hu)
      rw [Nat.succ_sub_one,mul_add] at x
      have a := (unit f hf ht ht' n i).1
      have b := (unit f hf ht ht' n (i+1)).1
      have x1 := mul_le_mul_of_nonneg_right (sub_le_sub_left le 1)
        (mul_nonneg (pow_nonneg rp d) a)
      have x2 := mul_le_of_le_one_left (show 0 ≤ (n.choose (d+1):ℚ)*p^(d+1) by positivity)
        (sub_le_self 1 hp)
      have y : p * single p f n (i+1) ≤ ratio^d * (t * single t f n (i+1)) +
          n.choose d * p^(d+1) := by
        cases d with
        | zero =>
          simp only [pow_zero,Nat.zero_add,pow_one,Nat.choose_zero_right,Nat.cast_one,one_mul]
          exact (mul_le_of_le_one_right hp (unit f hf hp hu n (i+1)).2).trans
            (le_add_of_nonneg_left (mul_nonneg ht b))
        | succ d =>
          have y := mul_le_mul_of_nonneg_left (ih (i+1) (d+1)) hp
          rw [Nat.succ_sub_one,mul_add] at y
          have z := mul_le_mul_of_nonneg_right bound (mul_nonneg (pow_nonneg rp d) b)
          rw [pow_succ ratio, pow_succ p (d+1)]
          linarith only [y,z]
      linarith only [x,x1,x2,y]

def tail : ℚ := ((2^40+71761947897:ℚ) * (36/Second.Zw))^94 / (Nat.factorial 94:ℚ)
theorem tailBound {n : ℕ} (hn : n ≤ 2^40+71761947897) {p : ℚ}
    (hp : 0 ≤ p) (pu : p ≤ 36/Second.Zw) :
    (n.choose 94 : ℚ)*p^94 ≤ tail := by
  have h : (n.choose 94 : ℚ) ≤ (n:ℚ)^94 / (Nat.factorial 94:ℚ) := Nat.choose_le_pow_div 94 n
  apply (mul_le_mul_of_nonneg_right h (pow_nonneg hp _)).trans
  rw [div_mul_eq_mul_div,←mul_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul (by exact_mod_cast hn) pu hp (by positivity)) _
#print axioms changeRate
#print axioms tailBound
end
end Short2755.Primary.RootGame.CellChoice.Build.Weak
-- probe orig032 1231
