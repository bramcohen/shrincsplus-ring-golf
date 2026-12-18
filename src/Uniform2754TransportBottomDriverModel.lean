import Uniform2754TransportBottomDriverEnsemble
namespace Uniform2754.Compiler.Tape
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
open Short2755.Primary.RootGame.Alias29.External.Stopped
open Short2755.Primary.RootGame
open Short2755 Short2755.Primary
open Windows RateAudit Counter92
structure Model (Q : ℕ) where
  cfg : Config
  sk : SecretKey
  oracle : Table → Hash
  reward : Table → ℚ
  rest : Table → Tape (Q-2) → ℚ
  remaining : cfg.Remaining Q sk oracle reward rest
  mass : ℕ
  covers : cfg.good.card ≤ mass

namespace Model
variable {Q : ℕ} (b : Model Q)
def amount := (∑ T ∈ b.cfg.good, b.reward T) / b.mass
def charge := b.cfg.price Q b.rest / b.mass
theorem under : b.amount ≤ b.charge :=
  div_le_div_of_nonneg_right
    (b.cfg.covered Q b.sk b.oracle b.reward b.rest b.remaining) (Nat.cast_nonneg _)

theorem spend (x : ℚ) (hx : Menu.c ≤ x) (lo : floorQ ≤ x) (hi : x ≤ 1) :
    b.charge ≤ (cost x (Q-2) * b.cfg.good.card + b.cfg.extra (Q-2) b.rest) / b.mass :=
  div_le_div_of_nonneg_right (b.cfg.actual_budget Q b.rest x hx lo hi) (Nat.cast_nonneg _)

theorem combined {I : Type} [Fintype I] (μ : Law I)
    (tables : I → Table) (ys : I → b.cfg.Outcome)
    (ok : ∀ k, b.cfg.actual (tables k) b.cfg.fuel (ys k))
    (law : ∀ f : Table → ℚ, (∑ T ∈ b.cfg.good, f T) / b.cfg.good.card = μ.ev (fun k => f (tables k)))
    (x : ℚ) (hx : Menu.c ≤ x) (lo : floorQ ≤ x) (hi : x ≤ 1)
    (e : ExternalData μ (b.cfg.ensemble tables ys ok) x (Q-2))
    (finish : ∀ k d, b.rest (tables k) d ≤ e.fee (Q-2) (k,d) +
      (1 - (1 - b.cfg.outputs d (tables k)) * e.survive (Q-2) (k,d)))
    (norm : b.mass = b.cfg.good.card) :
    b.amount ≤ cost x (Q-2) := by
  rw [amount,norm]
  exact b.cfg.joint_budget Q b.sk b.oracle b.reward b.rest μ tables ys ok b.remaining
    law x hx lo hi e finish
#print axioms combined
end Model
end
end Uniform2754.Compiler.Tape
