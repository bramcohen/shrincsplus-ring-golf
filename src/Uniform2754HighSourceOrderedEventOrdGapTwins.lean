import Uniform2754HighSourceOrderedEventOrdGapKernel

/-! At an unmarked free address, either of two incoming requests can
continue to either child. A marked child must have a unique supplier
and cannot receive any hidden request. -/
namespace Uniform2754.GapTransfer.Twins
noncomputable section

abbrev Mask := Bool × Bool

def sum (f : Mask → ℝ) : ℝ :=
  f (false,false) + f (false,true) + f (true,false) + f (true,true)

/-- An active slot sends either a hidden request of weight h or a
mark of weight a. If both slots send, both requests must be hidden. -/
def side (h a : ℝ) (s : Mask) : ℝ :=
  if s.1 then (if s.2 then h^2 else h+a)
  else (if s.2 then h+a else 1)

def fee (e : ℝ) (l r : Bool) : ℝ := if l || r then e else 1

def routes (e h k a b : ℝ) : ℝ :=
  sum fun l => sum fun r =>
    side h a l * side k b r * fee e l.1 r.1 * fee e l.2 r.2

def price (e h k a b : ℝ) : ℝ :=
  (1-e)^2 + 2*e*(1-e)*(1+h+a)*(1+k+b) +
    e^2*((1+h)^2+2*a)*((1+k)^2+2*b)

theorem expand (e h k a b : ℝ) : routes e h k a b = price e h k a b := by
  simp [routes, sum, side, fee, price]
  ring

theorem independent (e h k a b : ℝ)
    (hh : 0 ≤ h) (hk : 0 ≤ k) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    routes e h k a b ≤ (1 + e*((1+h+a)*(1+k+b)-1))^2 := by
  rw [expand]
  have left : (1+h)^2+2*a ≤ (1+h+a)^2 := by
    nlinarith only [mul_nonneg hh ha, sq_nonneg a]
  have right : (1+k)^2+2*b ≤ (1+k+b)^2 := by
    nlinarith only [mul_nonneg hk hb, sq_nonneg b]
  have step := mul_le_mul_of_nonneg_left (mul_le_mul left right
    (by linarith only [sq_nonneg (1+k),hb]) (sq_nonneg _)) (sq_nonneg e)
  unfold price
  linarith only [step]

#print axioms expand
#print axioms independent
end
end Uniform2754.GapTransfer.Twins
