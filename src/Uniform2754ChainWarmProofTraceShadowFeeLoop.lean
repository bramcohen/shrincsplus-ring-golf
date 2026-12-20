import Uniform2754ChainWarmProofTraceCore
import Uniform2754ChainWarmProofTraceShadowLoop
import Uniform2754ChainWarmProofTraceShadowRouted

namespace WarmCore.Intake.Shadow.Loop
set_option exponentiation.threshold 2048

def column (l v : ℕ) :=
  let count := 2*l+1
  let get := amount v
  Nat.add (add (fun j => Nat.mul (get j) ((2^1280)^j)) count)
    (Nat.mul (add get count) ((2^1280)^count))

theorem column_eq (l v : ℕ) :
    column l v = Lane.guarded (2^1280) (2*l+1) (amount v) := by
  simp only [column, add_eq, Lane.guarded, Lane.total]
  rfl

def collect (l : ℕ) (W : ℕ → ℕ → ℕ → ℕ) (D : ℕ → ℕ → ℕ) :=
  add (fun n => add (fun t =>
    let weight := add (W n t) (min t 1+1)
    if weight = 0 then 0 else Nat.mul weight (column l (D n t)))
    (n+1)) (l+1)

theorem collect_eq (l : ℕ) (W : ℕ → ℕ → ℕ → ℕ) (D : ℕ → ℕ → ℕ) :
    collect l W D = routedPacket (2^1280) l W (fun n t => amount (D n t)) := by
  simp only [collect, add_eq, routedPacket, routed]
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro t _
  rw [← Finset.sum_mul, column_eq]
  split
  next h => rw [h, zero_mul]
  · rfl

#print axioms collect_eq
end WarmCore.Intake.Shadow.Loop
