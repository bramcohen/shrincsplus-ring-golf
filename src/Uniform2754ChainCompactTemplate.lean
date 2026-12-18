import Alias29IntegerLane
namespace Uniform2754.ChainCompact
open Finset _root_.Alias29.Radix _root_.Alias29.Integer _root_.Alias29.Convolve
set_option maxHeartbeats 3200000
set_option maxRecDepth 14000
set_option exponentiation.threshold 1000000

/-- A twelve-bit significand, then an eight-bit shift. -/
def scalar (x : ℕ) := (x % 4096) * 2^((x / 4096) % 256)
def offset (tag : ℕ) := scalar tag
def slope (tag : ℕ) := scalar (tag / 2^20)
def slot (tag : ℕ) := tag / 2^40
def template (bits u i : ℕ) := (u / 2^((bits+1) * min 48 i)) % 2^(bits+1)
def value (bits u tag i : ℕ) :=
  offset tag * 2^bits + slope tag * template bits u i
def wide (bits u : ℕ) := encode B 66 (template bits u)
def response (bits u tag : ℕ) :=
  offset tag * 2^bits * encode B 66 (fun _ => 1) + slope tag * wide bits u

theorem scalar_lt (x : ℕ) : scalar x < 2^267 := by
  have h : x / 4096 % 256 ≤ 255 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have m : x % 4096 < 4096 := Nat.mod_lt _ (by decide)
  refine (Nat.mul_lt_mul_of_pos_right m (pow_pos (by decide : 0 < (2:ℕ)) _)).trans_le ?_
  exact (Nat.mul_le_mul_left 4096 (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) h)).trans (by decide)

theorem value_lt (bits u tag i : ℕ) (p : bits ≤ 24) : value bits u tag i < 2^293 := by
  have a : offset tag ≤ 2^267 := (scalar_lt _).le
  have b : slope tag ≤ 2^267 := (scalar_lt _).le
  have c : 2^bits ≤ (2:ℕ)^24 := Nat.pow_le_pow_right (by decide) p
  have d : template bits u i ≤ 2^25 := by
    refine (Nat.mod_lt _ (by positivity : 0 < (2:ℕ)^(bits+1))).le.trans ?_
    exact Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ p)
  exact (Nat.add_le_add (Nat.mul_le_mul a c) (Nat.mul_le_mul b d)).trans_lt (by decide)

theorem response_eq (bits u tag : ℕ) :
    response bits u tag = encode B 66 (value bits u tag) := by
  simp only [response,wide,encode,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp [value,add_mul,mul_assoc]

theorem response_read (bits u tag i : ℕ) (p : bits ≤ 24) (hi : i < 66) :
    unpack B (response bits u tag) i = value bits u tag i := by
  rw [response_eq]
  exact extract B (by decide) 66 _ (fun j _ => (value_lt bits u tag j p).trans (by decide)) i hi

theorem bound_encode (n : ℕ) (f : ℕ → ℕ) (h : ∀ i, f i < B) :
    encode B n f < B^n := by
  induction n with
  | zero => simp [encode]
  | succ n ih =>
    have hp : 0 < B^n := pow_pos (by decide) _
    unfold encode at *
    rw [sum_range_succ,pow_succ']
    have g := Nat.mul_le_mul_right (B^n) (h n)
    rw [Nat.succ_mul] at g
    omega

theorem compact_dot (a : Kernel) (bits u tag spent r : ℕ) (p : bits ≤ 24)
    (hs : spent ≤ 6) (hr : r < 65) (ha : ∀ j, a j < 2^170) :
    unpack B (lane (18-spent) (reversed B a)
      (Alias29.Integer.padded (response bits u tag))) r =
      dot a (unpack B (response bits u tag)) spent (r+1) := by
  refine readDot a (response bits u tag) spent r ?_ hs hr ?_
  · rw [response_eq]
    exact bound_encode 66 (value bits u tag) fun i => (value_lt bits u tag i p).trans (by decide)
  · unfold Alias29.Integer.size
    have hu : ∑ j, a j ≤ 12 * 2^170 := by
      simpa using (sum_le_sum (s:=univ) fun j _ => (ha j).le)
    have hv : ∑ i : Fin 83, unpack B (response bits u tag) (knots i) ≤ 83 * 2^293 := by
      have e (i : Fin 83) : unpack B (response bits u tag) (knots i) ≤ 2^293 := by
        rw [response_read _ _ _ _ p (by unfold knots; omega)]
        exact (value_lt _ _ _ _ p).le
      simpa using (sum_le_sum (s:=univ) fun i _ => e i)
    exact (Nat.mul_le_mul hu hv).trans_lt (by decide)

#print axioms response_read
#print axioms compact_dot
end Uniform2754.ChainCompact
