import Uniform2754TransportBottomDriverMixed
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

variable {Q : ℕ}

def Spare (z : Charge Q) (extra : Table → ℚ) : Prop :=
  ∀ T out (h : Success z.m z.pos z.key z.policy T z.fuel out) draw,
    let w := physicalLayout z.m z.pos
    let a := menusAt z.m z.pos z.key z.policy T z.fuel out h
    let u := studyAt z.m z.pos z.key z.policy T z.fuel out h z.again z.fs
    let t := w.build a u
    let cfg := z.setup (evidence z.policy T) out t.excluded
    let run := (install w a u draw cfg.1).machine (compile z.pg z.adv z.tp cfg.2)
    let p := fun i : Fin (Q-2) => run.action i.val
    Retained w a u T draw →
      extra T ≤ Action.refund w t.excluded p (original t)

structure Joint (Q : ℕ) extends Charge Q where
  extra : Table → ℚ
  spare : Spare toCharge extra

namespace Joint
variable (z : Joint Q)
theorem price :
    (∑ U ∈ successes z.m z.pos z.key z.policy z.fuel, (z.f U + z.extra U)) ≤
      ((Q-2 : ℕ) * Menu.f) * (successes z.m z.pos z.key z.policy z.fuel).card := by
  apply mixed_price z.m z.pos z.key z.policy z.fuel z.again z.fs z.pg z.tp z.adv (Q-2)
    z.setup (fun U => z.f U + z.extra U)
  intro T out h draw ret
  let w := physicalLayout z.m z.pos
  let a := menusAt z.m z.pos z.key z.policy T z.fuel out h
  let u := studyAt z.m z.pos z.key z.policy T z.fuel out h z.again z.fs
  let t := w.build a u
  let cfg := z.setup (evidence z.policy T) out t.excluded
  let run := (install w a u draw cfg.1).machine (compile z.pg z.adv z.tp cfg.2)
  let p := fun i : Fin (Q-2) => run.action i.val
  change _ ≤ Action.hits w t.excluded (dummy z.m) p (original t) +
    Action.refund w t.excluded p (original t)
  refine add_le_add ?_ (z.spare T out h draw ret)
  by_cases positive : 0 < z.f T
  · obtain ⟨cons,kg,floor,low,win,rest⟩ := z.lost T positive out h
    obtain ⟨good,diff⟩ := rest draw ret
    have ht : w.FromTable a u T := ⟨fun _ _ _ => rfl,fun _ _ => rfl⟩
    obtain ⟨i,clash⟩ := (installed_transfer w a u draw cfg.1 z.pg z.sk (z.oracle T) T
      z.tp z.adv cfg.2 cons ht ret kg floor low Q win good).resolve_left diff
    exact (z.one T).trans (Action.single w t.excluded (dummy z.m) p (original t) i
      (Action.clash_hit w (dummy z.m) (p i) a u _ (admitted t) clash))
  exact (le_of_not_gt positive).trans (Action.positive _ _ _ _ _)
def value : ℚ :=
  (∑ T ∈ successes z.m z.pos z.key z.policy z.fuel, (z.f T + z.extra T)) / z.mass

theorem le : z.value ≤ ((Q-2 : ℕ) : ℚ) * Menu.f := by
  have pos : 0 ≤ ((Q-2 : ℕ) : ℚ) * Menu.f := mul_nonneg (Nat.cast_nonneg _) (div_nonneg zero_le_one (pow_nonneg (by norm_num) _))
  unfold value
  by_cases hz : z.mass = 0
  · rw [hz,Nat.cast_zero,div_zero]
    exact pos
  apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz))).mpr
  exact z.price.trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr z.covers) pos)

#print axioms le
end Joint
end
end Uniform2754.Compiler
