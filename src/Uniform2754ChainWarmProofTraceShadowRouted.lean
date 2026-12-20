import Uniform2754ChainWarmProofTraceShadowGuardLane

namespace WarmCore.Intake.Shadow
open Finset

def routed (l : ℕ) (W : ℕ → ℕ → ℕ → ℕ) (P : ℕ → ℕ → ℕ) :=
  ∑ n ∈ range (l+1), ∑ t ∈ range (n+1), ∑ h ∈ range (min t 1+1), W n t h * P n t

def routedPacket (B l : ℕ) (W : ℕ → ℕ → ℕ → ℕ) (P : ℕ → ℕ → ℕ → ℕ) :=
  routed l W (fun n t => Lane.guarded B (2*l+1) (P n t))

theorem routed_read {B l j : ℕ} (hB : 0 < B) (hj : j < 2*l+1)
    (W : ℕ → ℕ → ℕ → ℕ) (P : ℕ → ℕ → ℕ → ℕ)
    (test : routedPacket B l W P / B^(2*l+1) < B) :
    routedPacket B l W P / B^j % B = routed l W (fun n t => P n t j) := by
  apply Lane.guarded_read (w := routed l W (fun n t => Lane.total (2*l+1) (P n t))) hB _ _ test
  · unfold routedPacket routed
    apply Lane.sum
    intro n _
    apply Lane.sum
    intro t _
    apply Lane.sum
    intro h _
    exact Lane.scale _ (Lane.guard_lane hB hj _)
  · simp only [routedPacket, routed, sum_mul]
    apply sum_le_sum
    intro n _
    apply sum_le_sum
    intro t _
    apply sum_le_sum
    intro h _
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (Lane.guard_le _ _ _)

#print axioms routed_read
end WarmCore.Intake.Shadow
