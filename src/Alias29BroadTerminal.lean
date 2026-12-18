import Alias29TerminalExact
import Alias29BroadGuard
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 19000
def reservePower (s : Count) := 3*s.tx + 2*s.ty + s.tz
def broadPrice (u q d : ℕ) (s : Count) :=
  unitScale * ((2:ℚ)^reservePower s * dyad (Integer.uniform u q d s.k))
theorem lateRate (q : ℕ) (s : Count) (hz : s.tz ≤ s.z) (hn : pastCount q s + s.z ≤ q-s.k) :
    quoteRate q s false ≤ 2^s.tz *
      ((Integer.amount s.k 0 (q-s.k) 0 false:ℚ) / (Integer.denom*2048^(q-s.k))) := by
  let l := pastCount q s
  let n := q-s.k
  have h := Integer.amountLate s.k l s.z s.tz n hz hn
  have h' : (2048:ℚ)^(n-(l+s.z)) * Integer.amount s.k l s.z s.tz false ≤
      (2:ℚ)^s.tz * Integer.amount s.k 0 n 0 false := by exact_mod_cast h
  have hp : 0 < Integer.denom := by decide +kernel
  rw [quoteRate,←amountEq,show Saturate.denom = Integer.denom from rfl]
  change (Integer.amount s.k l s.z s.tz false:ℚ) / (Integer.denom * 2048^(l+s.z)) ≤
    2^s.tz * ((Integer.amount s.k 0 n 0 false:ℚ) / (Integer.denom * 2048^n))
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have e : (2048:ℚ)^n = 2048^(n-(l+s.z))*2048^(l+s.z) := by
    rw [←pow_add,Nat.sub_add_cancel hn]
  rw [e]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right h' (by positivity))
theorem broadTerminal (u q : ℕ) (s : Count) (hz : s.tz ≤ s.z)
    (hn : pastCount q s + s.z ≤ q-s.k) (i : ℕ) :
    endPrice q unitScale s i ≤ broadPrice u q 0 s := by
  have h := scalePos
  have hp : 0 < Integer.denom := by decide +kernel
  have e : quoteRate q s false ≤ 2^reservePower s * dyad (Integer.uniform u q 0 s.k) := by
    refine (lateRate q s hz hn).trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
    · exact pow_le_pow_right₀ (by norm_num) (by unfold reservePower; omega)
    · rw [Integer.uniform,←Nat.cast_ofNat (R:=ℚ) (n:=2048),←Nat.cast_pow,←Nat.cast_mul]
      exact dyadUp _ _ (by positivity)
  unfold endPrice broadPrice
  dsimp only
  rw [mul_comm unitScale]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right e h.le)
  split
  · exact le_rfl
  · apply quoteLinear _ _ h.le
    · unfold quoteRate; positivity
    · unfold quoteRate ratio Lanes.factor Moment.width; positivity
#print axioms broadTerminal
end
end Short2755.Primary.RootGame.Alias29.Reentry
