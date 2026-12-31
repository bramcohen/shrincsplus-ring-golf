import HonestRetryTape
import HonestCostTransfer
open ShrincsGolf OracleComp Alias29.Contest
open scoped BigOperators
set_option autoImplicit false
namespace Alias29.SignRetry
structure PaidLoop (S A : Type) where
 visit : Visit S A
 charge : Nat → Nat → S → A → Nat
 start : S
 setup : Nat
namespace PaidLoop
variable {S A : Type} (p : PaidLoop S A)
def continuation (V : Nat → Nat → S → ℝ) (n k : Nat) : Decision S → ℝ
 | .issue => 1
 | .skip t => V n (k+1) t
 | .retry t => V n k t
variable [Fintype A] [Nonempty A]
noncomputable def stepPrice (V : Nat → Nat → S → ℝ) (n k : Nat) (s : S) : ℝ :=
 𝔼 a, blockRate BUDGET_SIGN ^ p.charge n k s a * continuation V n k (p.visit n k s a)
structure Bound (fuel slots : Nat) (safe : S → Prop) (V : Nat → Nat → S → ℝ) : Prop where
 init : safe p.start
 empty : ∀ k ≤ slots, ∀ s, safe s → 1 ≤ V 0 k s
 stop : ∀ n ≤ fuel, ∀ s, safe s → 1 ≤ V n 0 s
 next : ∀ n < fuel, ∀ k < slots, ∀ s, safe s → ∀ a,
  match p.visit n k s a with
  | .issue => True
  | .skip t | .retry t => safe t
 step : ∀ n < fuel, ∀ k < slots, ∀ s, safe s → p.stepPrice V n k s ≤ V (n+1) (k+1) s
variable {p : PaidLoop S A} {fuel slots : Nat} {safe : S → Prop} {V : Nat → Nat → S → ℝ}
 {live : Nat → Nat → S → Prop}
omit [Nonempty A] in
variable {X Pad Env : Type} [Fintype X] [Fintype Pad] [Nonempty Pad] [Fintype Env]
end PaidLoop
end Alias29.SignRetry
