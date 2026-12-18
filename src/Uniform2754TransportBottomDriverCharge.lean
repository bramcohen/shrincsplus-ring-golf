import Uniform2754TransportBottomDriverActual
namespace Uniform2754.Compiler
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport
set_option linter.constructorNameAsVariable false
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins execute)
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false

structure Charge (Q : ℕ) where
  m : Width
  pos : Place
  key : Menu.Answer
  policy : Bottom.EnvironmentData → Calls.Request
  fuel : ℕ
  again : List (Owner m)
  fs : List (Visit (physicalLayout m pos))
  sz : Sizes
  pg : Programs sz
  tp : Coins
  adv : Adversary sz
  setup : SetupAt m sz
  sk : SecretKey
  oracle : Table → Hash
  f : Table → ℚ
  one : ∀ T, f T ≤ 1
  lost : ∀ T, 0 < f T → Lost m pos key policy fuel again fs pg tp adv Q setup sk oracle T
  mass : ℕ
  covers : (successes m pos key policy fuel).card ≤ mass

namespace Charge
variable {Q : ℕ} (z : Charge Q)

def value : ℚ :=
  (∑ T ∈ successes z.m z.pos z.key z.policy z.fuel, z.f T) / z.mass

theorem le : z.value ≤ ((Q-2 : ℕ) : ℚ) * Menu.f := by
  have pos : 0 ≤ ((Q-2 : ℕ) : ℚ) * Menu.f := mul_nonneg (Nat.cast_nonneg _) (div_nonneg zero_le_one (pow_nonneg (by norm_num) _))
  unfold value
  by_cases hz : z.mass = 0
  · rw [hz,Nat.cast_zero,div_zero]
    exact pos
  apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz))).mpr
  exact (lost_price z.m z.pos z.key z.policy z.fuel z.again z.fs z.pg z.tp z.adv Q
    z.setup z.sk z.oracle z.f z.one z.lost).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr z.covers) pos)

#print axioms le
end Charge
end
end Uniform2754.Compiler
