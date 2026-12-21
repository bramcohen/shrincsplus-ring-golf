import Uniform2754LateWeightedRank
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Uniform2754LateWeightedContext

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted

namespace Rank

def creditAt (t : ℕ) (v : Node) : ℚ := v.credit / (base:ℚ)^(t%4)
def ratio (b run k : ℕ) (last : Bool) (a : Check) : ℚ :=
  (charge b run k last a : ℚ) / base

def blockFee (t : ℕ) (last : Bool) : ℚ :=
  if t%4 == 3 || last then (inflation (t/4) : ℚ)/1000 else 1

theorem credit_nn (t : ℕ) (v : Node) : 0 ≤ creditAt t v := by unfold creditAt; positivity

theorem pay_close {v w : Node} {t k : ℕ} {a : Check} {last : Bool}
    (fits : w.fits t last)
    (cr : w.credit = v.credit * charge (t/4) v.run k last a) :
    (rankPrice t last (w.marks.active ++ w.marks.retired) : ℚ) / unit ≤
      creditAt t v * ratio (t/4) v.run k last a * ((inflation (t/4) : ℚ)/1000) := by
  have bu : 0 < (unit:ℚ) := by norm_num [unit]
  have bb : 0 < (base:ℚ) := by norm_num [base]
  unfold Node.fits at fits
  rw [cr,pow_succ] at fits
  unfold creditAt ratio
  rw [div_mul_div_comm, div_mul_div_comm, div_le_div_iff₀ bu (by positivity)]
  rw [mul_comm _ (unit:ℚ)]
  exact_mod_cast (show _ ≤ unit * (v.credit * charge (t/4) v.run k last a *
    inflation (t/4)) by simpa only [mul_assoc] using fits)

theorem pay_open {v w : Node} {t k : ℕ} {a : Check} (e : t%4 ≠ 3)
    (cr : w.credit = v.credit * charge (t/4) v.run k false a) :
    creditAt (t+1) w.arrange = creditAt t v * ratio (t/4) v.run k false a := by
  unfold creditAt ratio Node.arrange
  rw [show (t+1)%4=t%4+1 by omega, pow_succ, div_mul_div_comm]
  simp [cr]

#print axioms pay_close
end Rank
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
