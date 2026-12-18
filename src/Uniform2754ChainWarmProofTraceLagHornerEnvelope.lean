import Uniform2754ChainWarmProofTraceLagHornerFinal
namespace WarmCore.Intake.Light.Lag.Horner
set_option maxHeartbeats 650000

def riseAt (N : ℕ → ℕ) (j : ℕ) :=
  if N j ≤ N 0 then 0 else (N j - N 0) / (2^j - 1) + 1

def rise (N : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => max (rise N j) (riseAt N (j+1))

def anchor (N : ℕ → ℕ) (m : ℕ) := max (N 0) (rise N m)

theorem point (N : ℕ → ℕ) (j : ℕ) :
    N j ≤ N 0 + (2^j - 1)*riseAt N j := by
  unfold riseAt
  split
  · next h => exact le_trans h (Nat.le_add_right _ _)
  next h =>
    have hj : j ≠ 0 := by intro e; subst j; exact h le_rfl
    have hp : 0 < 2^j-1 := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) hj)
    have hdiv := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self ((N j - N 0)/(2^j-1)))
    rw [mul_comm,Nat.succ_eq_add_one] at hdiv
    omega

theorem capRise (N : ℕ → ℕ) (m j : ℕ) (hj : j ≤ m) : riseAt N j ≤ rise N m := by
  induction m with
  | zero => rw [show j=0 by omega]; simp [riseAt,rise]
  | succ m ih =>
    rw [rise]
    rcases Nat.eq_or_lt_of_le hj with h|h
    · rw [h]; exact le_max_right _ _
    · exact le_trans (ih (by omega)) (le_max_left _ _)

theorem envelope (N : ℕ → ℕ) (m j : ℕ) (hj : j ≤ m) :
    N j ≤ anchor N m + (2^j - 1)*rise N m :=
  le_trans (point N j) (Nat.add_le_add (le_max_left _ _) (Nat.mul_le_mul_left _ (capRise N m j hj)))

theorem scaled (N : ℕ → ℕ) (m j : ℕ) (hj : j ≤ m) (d : ℚ) (hd : 0 < d) :
    (N j:ℚ)/d ≤ (anchor N m:ℚ)/d + ((2:ℚ)^j - 1)*((rise N m:ℚ)/d) := by
  rw [←mul_div_assoc,←add_div]
  apply div_le_div_of_nonneg_right _ hd.le
  have hn : 1 ≤ (2:ℕ)^j := Nat.one_le_pow _ _ (by decide)
  have he := (Nat.cast_le (α:=ℚ)).mpr (envelope N m j hj)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hn,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat] at he
  exact he

#print axioms scaled
