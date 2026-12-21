import Uniform2754LateWeightedFlow

/-! At large counts the idle test has the same price as skipping. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted


open Rank
namespace Stage

theorem idle_large (B : Stage) {k : ℕ} (hk : 5 ≤ k) (i m : ℕ) :
    (B.atK k).idle i m = (B.atK k).go (nextCount i m) false B.p false .skip := by
  have on : idleOn B.r B.t k B.p m = true := by
    simp [idleOn,show (k != 0) = true by simp; omega]
  have h : (B.atK k).go (nextCount i m) false B.p false .old =
      (B.atK k).go (nextCount i m) false B.p false .skip := by
    rw [large_go B hk,large_go B hk]
    simp [fee,ratio,charge]
  unfold idle
  erw [if_pos on]
  unfold idleTest
  split
  · exact h
  · rfl

def lineCost (B : Stage) (date dist limit y x : ℕ) :=
  (B.rateAt date dist limit).total y x

theorem Good.line_nn {B : Stage} (good : B.Good) (date dist limit : ℕ)
    {y x : ℕ} (le : x ≤ y) : 0 ≤ B.lineCost date dist limit y x := by
  have nn := rates_nn (r := B.r) (t := B.t) (d := date) (dist := dist) (limit := limit)
    good.ok.u good.gd.l
  unfold lineCost rateAt
  rw [Rates.expand _ _ _ le]
  exact add_nonneg (mul_nonneg nn.1 (by positivity)) (mul_nonneg nn.2 (by positivity))

def modeCost (B : Stage) (m y x k i : ℕ) :=
  gate (B.t == B.r.last) k i (((B.atK k).mode i m y).eval x)

theorem cost_last (B : Stage) {m y x k i : ℕ} (hk : 5 ≤ k) (last : B.t = B.r.last) :
    B.modeCost m y x k i = B.flow m 0 false B.p false .skip true k i := by
  dsimp only [modeCost,mode]
  erw [if_pos (beq_iff_eq.mpr last)]
  rw [Quad.eval_scale, idle_large B hk]
  have eq : (B.atK k).mult m = B.mult m := rfl
  rw [eq]
  simp only [flow,gate,beq_iff_eq.mpr last,Quad.eval,mul_zero,add_zero]
  split <;> simp

#print axioms cost_last
end Stage
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
