import Uniform2754ChainWarmProofTraceLight
import Uniform2754ChainWarmProofTraceCube16B1

/-! Statement and proofs; built by the lead before landing.

WalkGuard, inequality (2) of the note Uniform2754WorkerThreeWalkGuard §1, first cube (width 16, block one).
For a cube `A` and an input count `k`, `cubeSum A k = ∑_{n=0}^{min(25,28-k)} C(28-k,n) 4^n B(k,n)` with
`B(k,n) = ∑_{t=0}^n Packet.bound (A (k+n) n t) (k+n)`; `CubeAt A k` is `cubeSum A k ≤ P = 2^500`.
`cube16B1All` checks all 29 values of `k` for `WarmCore.Cube16B1.data` as a Bool statement by
`decide +kernel`; `cube16B1` is the usual form. -/
namespace WarmCore.Intake.Light
open Token
set_option exponentiation.threshold 65536
set_option maxRecDepth 32000

/-- The bound `B(k,n)`: the sum over `t` of the packet bounds of the cube entries at load `k+n`. -/
def packetSum (A : Cube) (k n : Nat) : Nat :=
  accumulate (fun t => Packet.bound (A (k+n) n t) (k+n)) (n+1)

/-- The left side of (2) for the cube `A` and the input count `k`. -/
def cubeSum (A : Cube) (k : Nat) : Nat :=
  accumulate (fun n => comb (28-k) n * 4^n * packetSum A k n) (min 25 (28-k) + 1)

/-- Inequality (2) at the input count `k`. -/
abbrev CubeAt (A : Cube) (k : Nat) : Prop := cubeSum A k ≤ 2^500

theorem cube16B1All :
    (List.range 29).all (fun k => decide (CubeAt WarmCore.Cube16B1.data k)) = true := by
  decide +kernel

theorem cube16B1 : ∀ k, k ≤ 28 → CubeAt WarmCore.Cube16B1.data k := by
  intro k hk
  have h := List.all_eq_true.mp cube16B1All k (List.mem_range.mpr (by omega))
  exact of_decide_eq_true h

#print axioms cube16B1All
#print axioms cube16B1
end WarmCore.Intake.Light
