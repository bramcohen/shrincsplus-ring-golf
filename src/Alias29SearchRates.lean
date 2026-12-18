import Alias29SearchCost
import Alias29Powers

/-! Real interpretation of the evaluator power checks. Power lemmas
from hybrid-sub Match CostSound, CostRoot and CostSearch. -/
namespace Alias29.SearchCost
set_option maxHeartbeats 1000000
lemma S_pos : (0 : ℝ) < S := by norm_num [S]
lemma W_pos : (0 : ℝ) < W := by norm_num [W]

lemma up_ge {x y : ℝ} {a b : ℕ} (_hx : 0 ≤ x) (hy : 0 ≤ y) (ha : x * S ≤ a) (hb : y * S ≤ b) : x * y * S ≤ up a b := by
  have h1 : (a * b : ℝ) ≤ S * (up a b : ℕ) := by
    have : a * b < S * (a * b / S + 1) := Nat.lt_mul_div_succ _ (by decide)
    exact_mod_cast this.le
  have h2 : x * S * (y * S) ≤ a * b := mul_le_mul ha hb (mul_nonneg hy S_pos.le) (Nat.cast_nonneg _)
  have : S * (x * y * S) ≤ (S : ℝ) * (up a b : ℕ) := by nlinarith
  exact le_of_mul_le_mul_left this S_pos
lemma dn_le {x y : ℝ} {a b : ℕ} (hx : 0 ≤ x) (ha : a ≤ x * S) (hb : b ≤ y * S) : (dn a b : ℝ) ≤ x * y * S := by
  have s := S_pos
  have h1 : (S : ℝ) * (dn a b : ℕ) ≤ a * b := by exact_mod_cast Nat.mul_div_le (a * b) S
  have h2 : (a * b : ℝ) ≤ x * S * (y * S) := mul_le_mul ha hb (Nat.cast_nonneg _) (by positivity)
  have : (S : ℝ) * (dn a b : ℕ) ≤ S * (x * y * S) := by nlinarith
  exact le_of_mul_le_mul_left this s

lemma half (n f : ℕ) (h : n < 2 ^ (f + 1)) : n / 2 < 2 ^ f ∧ (n % 2 = 1 ∧ n = n / 2 + n / 2 + 1 ∨ ¬ n % 2 = 1 ∧ n = n / 2 + n / 2) := by
  rw [pow_succ] at h; omega

lemma beq_one (n : ℕ) : (n % 2 = 1 → Nat.beq (n % 2) 1 = true) ∧ (¬ n % 2 = 1 → Nat.beq (n % 2) 1 = false) :=
  ⟨fun h => by rw [h]; rfl, fun h => Bool.eq_false_iff.2 fun h' => h (Nat.eq_of_beq_eq_true h')⟩

lemma pwU_ge {X : ℝ} {x : ℕ} (h0 : 0 ≤ X) (hx : X * S ≤ x) : ∀ f n, n < 2 ^ f → X ^ n * S ≤ pwU x f n
  | 0, n, h => by
    obtain rfl : n = 0 := by simpa using h
    simp [pwU]
  | f + 1, n, h => by
    obtain ⟨h1, h2⟩ := half n f h
    have ih := pwU_ge h0 hx f (n / 2) h1
    have e : pwU x (f + 1) n = cond (Nat.beq (n % 2) 1) (up (up (pwU x f (n / 2)) (pwU x f (n / 2))) x) (up (pwU x f (n / 2)) (pwU x f (n / 2))) := rfl
    have u2 := up_ge (by positivity) (by positivity) ih ih
    rcases h2 with ⟨a, b⟩ | ⟨a, b⟩
    · rw [e, (beq_one n).1 a, cond_true]
      conv_lhs => rw [b, pow_succ, pow_add]
      exact up_ge (by positivity) h0 u2 hx
    · rw [e, (beq_one n).2 a, cond_false]
      conv_lhs => rw [b, pow_add]
      exact u2

lemma pwL_le {X : ℝ} {x : ℕ} (h0 : 0 ≤ X) (hx : x ≤ X * S) : ∀ f n, n < 2 ^ f → (pwL x f n : ℝ) ≤ X ^ n * S
  | 0, n, h => by
    obtain rfl : n = 0 := by simpa using h
    simp [pwL]
  | f + 1, n, h => by
    obtain ⟨h1, h2⟩ := half n f h
    have ih := pwL_le h0 hx f (n / 2) h1
    have e : pwL x (f + 1) n = cond (Nat.beq (n % 2) 1) (dn (dn (pwL x f (n / 2)) (pwL x f (n / 2))) x) (dn (pwL x f (n / 2)) (pwL x f (n / 2))) := rfl
    have u2 := dn_le (by positivity) ih ih
    rcases h2 with ⟨a, b⟩ | ⟨a, b⟩
    · rw [e, (beq_one n).1 a, cond_true]
      conv_rhs => rw [b, pow_succ, pow_add]
      exact dn_le (by positivity) u2 hx
    · rw [e, (beq_one n).2 a, cond_false]
      conv_rhs => rw [b, pow_add]
      exact u2

/-- The rate `2 ^ (16 / Q)` lies between `a / S` and `b / S`. -/
lemma rate {z : ℝ} {Q a b : ℕ} (z0 : 0 ≤ z) (hQ : Q < 2 ^ 22) (hQ0 : Q ≠ 0) (hz : z ^ Q = 2 ^ 16)
    (hb : Nat.ble (2 ^ 16 * S) (pwL b 22 Q) = true) (ha : Nat.ble (pwU a 22 Q) (2 ^ 16 * S) = true) :
    z * S ≤ b ∧ a ≤ z * S := by
  have s := S_pos
  have hb : ((2 ^ 16 * S : ℕ) : ℝ) ≤ pwL b 22 Q := by exact_mod_cast Nat.le_of_ble_eq_true hb
  have ha : (pwU a 22 Q : ℝ) ≤ ((2 ^ 16 * S : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true ha
  push_cast at ha hb
  have hz : z ^ Q = 65536 := by rw [hz]; norm_num
  constructor
  · have h := hb.trans (pwL_le (X := b / S) (by positivity) (by rw [div_mul_cancel₀ _ s.ne']) 22 Q hQ)
    have h := le_of_mul_le_mul_right h s
    rw [← hz] at h
    have := (pow_le_pow_iff_left₀ z0 (by positivity) hQ0).1 h
    rwa [le_div_iff₀ s] at this
  · have h := (pwU_ge (X := a / S) (by positivity) (by rw [div_mul_cancel₀ _ s.ne']) 22 Q hQ).trans ha
    have h := le_of_mul_le_mul_right h s
    rw [← hz] at h
    have := (pow_le_pow_iff_left₀ (by positivity) z0 hQ0).1 h
    rwa [div_le_iff₀ s] at this
theorem zR_one (Q : Nat) : 1 ≤ Alias29.Signing.rate Q := Real.one_le_rpow (by norm_num) (by positivity)
theorem zR_pow {Q : Nat} (h : Q ≠ 0) : Alias29.Signing.rate Q ^ Q = 2 ^ 16 := by
  have : (Q : ℝ) ≠ 0 := by exact_mod_cast h
  rw [Alias29.Signing.rate, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ this]; norm_num

theorem zS_rate : Alias29.Signing.rate 3744996 * S ≤ (18446798701602677395 : ℕ) ∧ ((18446798701602677371 : ℕ) : ℝ) ≤ Alias29.Signing.rate 3744996 * S :=
  rate (by have := zR_one 3744996; linarith) (by norm_num) (by norm_num) (zR_pow (by norm_num)) (by decide +kernel) (by decide +kernel)
theorem zK_rate : Alias29.Signing.rate 395263 * S ≤ (18447261662779191468 : ℕ) ∧ ((18447261662779191444 : ℕ) : ℝ) ≤ Alias29.Signing.rate 395263 * S :=
  rate (by have := zR_one 395263; linarith) (by norm_num) (by norm_num) (zR_pow (by norm_num)) (by decide +kernel) (by decide +kernel)

open Alt131
noncomputable section

/-- Shortage upper inputs to the rare-event comparison. Owner searches
use at most 819689 calls, so the entire moment multiplier is at most 16. -/
def shortage (i : ℕ) : ℚ :=
  if i = 4 then 8/2^32+7/2^36 else
  if 5 ≤ i then 31/2^36+32/2^80 else 1/2^(ER i)
def rare (i : ℕ) : ℚ := shortage i + 1/2^86
def charge (i : ℕ) := if i < 3 then mT i + Signing.hard i else mF + Signing.hard 3
def exponent (i : ℕ) := if i < 3 then 9 else 4
def M : ℕ := 2^40+1
theorem margins : ∀ i < 7, i ≠ 3 →
    16*charge i ≤ BUDGET_SIGN * exponent i ∧
    0 ≤ rare i ∧ rare i * 2^exponent i ≤ (M : ℚ)/S := by decide +kernel

theorem fee_power {B n d : ℕ} (hb : 0 < B) (hn : 16*n ≤ B*d) :
    Signing.rate B ^ n ≤ (2:ℝ)^d := by
  rw [Signing.rate_pow,← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hB : (0 : ℝ) < B := by exact_mod_cast hb
  rw [div_mul_eq_mul_div,div_le_iff₀ hB,mul_comm (d:ℝ)]
  exact_mod_cast hn

theorem rare_bound {i n : ℕ} (hi : i < 7) (h3 : i ≠ 3) (hn : n ≤ charge i)
    {p : ℝ} (hp : p ≤ (rare i : ℝ)) :
    p * Signing.rate BUDGET_SIGN ^ n ≤ (M : ℝ)/S := by
  obtain ⟨hn',hr,hm⟩ := margins i hi h3
  have hpow := fee_power (show 0 < BUDGET_SIGN by decide) ((Nat.mul_le_mul_left 16 hn).trans hn')
  have hpos : 0 ≤ Signing.rate BUDGET_SIGN := by unfold Signing.rate; positivity
  exact (mul_le_mul hp hpow (by positivity) (by exact_mod_cast hr)).trans (by
    have h := (Rat.cast_le (K:=ℝ)).mpr hm
    push_cast at h
    exact h)

theorem top_rare_bound {B n : ℕ} (hb : B = 395263 ∨ B = BUDGET_SIGN)
    (hn : n ≤ 101364) {p : ℝ} (hp : p ≤ (1:ℝ)/2^100 + 1/2^86) :
    p * Signing.rate B ^ n ≤ (1:ℝ)/S := by
  have hB : 395263 ≤ B := by unfold BUDGET_SIGN at *; omega
  have hpw := fee_power (B:=B) (n:=n) (d:=16) (by omega) (by omega)
  have hpos : 0 ≤ Signing.rate B := by unfold Signing.rate; positivity
  exact (mul_le_mul hp hpw (by positivity) (by positivity)).trans (by norm_num [S])

theorem root_pay {R m sr za n : ℕ} {z : ℝ}
    (hz : 0 ≤ z) (hl : (za : ℝ) ≤ z*S) (hn : n < 2^16)
    (ok : (R + m)*10^10 ≤ pwL za 16 n * sr) :
    (R : ℝ)/S + (m : ℝ)/S ≤ (sr : ℝ)/10^10 * z^n := by
  have a : ((R : ℝ)+m)*10^10 ≤ (pwL za 16 n : ℝ)*sr := by exact_mod_cast ok
  have b := a.trans (mul_le_mul_of_nonneg_right (pwL_le hz hl 16 n hn) (Nat.cast_nonneg sr))
  rw [← add_div,div_le_iff₀ S_pos,div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith

#print axioms zK_rate
#print axioms rare_bound
#print axioms root_pay
end
end Alias29.SearchCost
