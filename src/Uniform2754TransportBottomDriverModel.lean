import Uniform2754TransportBottomDriverJoinData
namespace Uniform2754.Compiler.Tape
noncomputable section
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
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
namespace Config
open Short2755.Primary.RootGame.Alias29.External.Stopped
open Short2755.Primary.RootGame
open Short2755 Short2755.Primary
open Windows RateAudit Counter92

variable (z : Config) (T : Table) (out : z.Outcome) (h : z.actual T z.fuel out)
def scenario : Scenario where
  K := Owner z.m
  A := Layout.Tape
  sz := z.sz
  w := z.layout
  a := z.menus T out h
  u := z.study T out h
  draw := physicalDraw z.layout (z.menus T out h) (z.study T out h) T
  s := (z.cfg T out h).1
  pg := compile z.pg z.adv z.tp (z.cfg T out h).2

include h in
theorem spent_eq {n : ℕ} (d : Tape n) :
    z.expense d T = (z.scenario T out h).spent d n := by
  rw [expense,z.get_eq T out h,Scenario.spent,← Fin.sum_univ_eq_sum_range]
  rfl

include h in
theorem output_eq {n : ℕ} (d : Tape n) :
    z.outputs d T = 1 - (z.scenario T out h).clean d n := by
  rw [outputs,z.get_eq T out h]
  rfl

variable (Q : ℕ) (sk : SecretKey) (oracle : Table → Hash)
    (reward : Table → ℚ) (rest : Table → Tape (Q-2) → ℚ)
    {I : Type} [Fintype I] (μ : Law I) (tables : I → Table) (ys : I → z.Outcome)
    (ok : ∀ k, z.actual (tables k) z.fuel (ys k))

def ensemble (k : I) := z.scenario (tables k) (ys k) (ok k)

theorem joint_budget
    (other : z.Remaining Q sk oracle reward rest)
    (marginal : ∀ f : Table → ℚ,
      (∑ R ∈ z.good, f R) / z.good.card = μ.ev (fun k => f (tables k)))
    (x : ℚ) (hx : Menu.c ≤ x) (lo : floorQ ≤ x) (hi : x ≤ 1)
    (e : ExternalData μ (z.ensemble tables ys ok) x (Q-2))
    (finish : ∀ k d, rest (tables k) d ≤ e.fee (Q-2) (k,d) +
      (1 - (1 - z.outputs d (tables k)) * e.survive (Q-2) (k,d))) :
    (∑ R ∈ z.good, reward R) / z.good.card ≤ cost x (Q-2) := by
  refine le_trans (div_le_div_of_nonneg_right
    (z.covered Q sk oracle reward rest other) (Nat.cast_nonneg _)) ?_
  unfold price
  rw [marginal]
  apply combined_cost μ (z.ensemble tables ys ok) x hx lo hi (joinData μ _ x e)
    (fun p => z.expense p.2 (tables p.1) + rest (tables p.1) p.2)
  rintro ⟨k,d⟩
  have a := finish k d
  rw [z.output_eq _ _ (ok k) d,sub_sub_cancel] at a
  simp only [joinData,joinedFrame,ensemble,z.spent_eq _ _ (ok k) d,add_assoc]
  exact add_le_add le_rfl a

end Config
end
noncomputable section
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
end Model
end
end Uniform2754.Compiler.Tape
