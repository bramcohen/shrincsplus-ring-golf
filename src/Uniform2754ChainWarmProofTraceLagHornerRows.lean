import Uniform2754ChainWarmProofTraceLagHornerShape
namespace WarmCore.Intake.Light.Lag.Horner
set_option maxHeartbeats 300000

theorem hstep_eq (y h a b v prev : ℕ) :
    v*y+(v <<< (width+1))+2*prev+
      (if h=0 then a + b*y + (b <<< (width+2)) else if h=1 then 4*b else 0) =
    hstep y h a b v prev radix := by
  unfold hstep
  by_cases z : h=0 <;> simp only [Nat.shiftLeft_eq,pow_add,radix,Nat.cast_id,z,if_true,if_false] <;> ring

theorem pushH_get (q L y t a b h prev : ℕ) (V : Vector) {j : ℕ} (hj : j<V.length) :
    (pushH q L y t a b h prev V).getD j 0 =
      trim q L (t+(h+j)) (hstep y (h+j) a b (V.getD j 0)
        (if j=0 then prev else V.getD (j-1) 0) radix) := by
  induction V generalizing j h prev with
  | nil => simp at hj
  | cons v V ih =>
    cases j with
    | zero =>
      exact congrArg (trim q L (t+h)) (hstep_eq y h a b v prev)
    | succ j =>
      have h' : j < V.length := by simpa using hj
      change (pushH q L y t a b (h+1) v V).getD j 0 = _
      rw [ih _ _ h',show h+1+j=h+j.succ by omega]
      cases j <;> rfl

