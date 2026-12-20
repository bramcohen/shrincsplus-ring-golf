import Mathlib.Tactic.FieldSimp
import Uniform2754LatePrefixNested
import Mathlib.Tactic.Ring

/-! Normalize the Bellman summands so that the pending-pair average
and per-site probabilities can be applied outside the continuation. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix

def unitMove (v : Move) : Move := {v with weight := 1,shift := 0}

def resume (price : Price) (r : Row) (t : ℕ) (f : State → ℚ) (s : State)
    (m : Marks) (v : Move) := multiplier price r t s m v * f (target r t s m v)

theorem resume_nn (price : Price) (r : Row) (t : ℕ) (f : State → ℚ) (s : State)
    (m : Marks) (v : Move) (nn : ∀ z, 0 ≤ f z) : 0 ≤ resume price r t f s m v := by
  apply mul_nonneg _ (nn _)
  unfold multiplier
  dsimp only
  split <;> positivity

theorem normalize_reward (price : Price) (r : Row) (t : ℕ) (f : State → ℚ) (s : State)
    (m : Marks) (v : Move) :
    reward price r t f s m v =
      (v.weight / (2:ℚ)^v.shift) * resume price r t f s m (unitMove v) := by
  rw [reward,amount,mul_assoc]
  rfl

def unitRate (n : ℕ) : ℚ := (n : ℚ) / 2^48

theorem norm_idle (k w : ℕ) :
    (2:ℚ)^k * ((w:ℚ)/2^(k+2)) = (w:ℚ)/4 := by
  rw [pow_add]
  field_simp
  ring

theorem norm_half (k w a : ℕ) :
    (2:ℚ)^k * (↑(w*a) / (2:ℚ)^(k+2+49)) = (w:ℚ)/4 * (unitRate a / 2) := by
  rw [Nat.cast_mul,pow_add,pow_add,unitRate]
  field_simp
  ring

theorem norm_leave (k w a : ℕ) (discount : Bool) :
    (2:ℚ)^k * (↑(w*a) / (2:ℚ)^(k+2+48+discount.toNat)) =
      (w:ℚ)/4 * (unitRate a / 2 * (if discount then 1 else 2)) := by
  cases discount <;> simp only [Nat.cast_mul,pow_add,unitRate,Bool.toNat_true,
    Bool.toNat_false,if_true,Bool.false_eq_true,if_false] <;> field_simp <;> ring

theorem norm_pair (k w a b : ℕ) :
    (2:ℚ)^k * (↑(w*a*b) / (2:ℚ)^(k+2+96)) =
      (w:ℚ)/4 * (unitRate a * unitRate b) := by
  simp only [Nat.cast_mul,pow_add,unitRate]
  field_simp
  ring

#print axioms norm_pair
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
