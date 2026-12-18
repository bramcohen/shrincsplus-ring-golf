import Uniform2754TransportBottomDriverCharges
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
private theorem equal_capacity {K : Type} {n : ℕ}
    (w : Layout K) (E : K × Coord → Finset Label) (d : K × Coord)
    (p q : Fin n → Layout.Action (K × Coord)) (x : K × Coord → Label)
    (eq : ∀ i, (p i).view x = (q i).view x) :
    Action.hits w E d p x + Action.refund w E p x =
    Action.hits w E d q x + Action.refund w E q x := by
  congr 1
  · apply sum_congr rfl
    intro i _
    have he : Probe.hit (Action.query w E d (p i)) x ↔ Probe.hit (Action.query w E d (q i)) x := by
      rw [Action.hit_iff,Action.hit_iff,eq i]
    simp only [Probe.debit,he]
  · unfold Action.refund Action.bill
    apply congrArg ((n : ℚ) * Menu.f - ·)
    apply sum_congr rfl
    intro i _
    have he : Action.live w E (p i) x ↔ Action.live w E (q i) x := by
      rw [Action.live,Action.live,eq i]
    simp only [Action.rent,Probe.rent,he]

namespace Config
variable (z : Config) {n : ℕ} (d : Tape n)

theorem adapt :
    (∑ T ∈ z.good, z.guesses d T) ≤ ∑ T ∈ z.good, z.expense d T := by
  have bound := mixed_price z.m z.pos z.key z.policy z.fuel z.again z.fs z.pg z.tp z.adv n
    (z.service d) (z.input d)
  have ok : (∑ T ∈ z.good, z.input d T) ≤ n * Menu.f * z.good.card := by
    apply bound
    intro T out h draw ret
    rw [input,z.get_eq T out h]
    let w := z.layout
    let a := z.menus T out h
    let u := z.study T out h
    let x := original (w.build a u)
    let c := z.cfg T out h
    let t := compile z.pg z.adv z.tp c.2
    apply le_of_eq
    apply equal_capacity w (w.build a u).excluded (dummy z.m)
      (z.tests d T out h (physicalDraw w a u T)) (z.tests d T out h draw) x
    intro i
    have he := retained_run w a u T draw (taped c.1 (gate w) d) t ret i.val
    dsimp only at he
    simp only [tests,action,PublicRun.action]
    rw [he]
    rfl
  simp only [guesses,sum_sub_distrib,sum_const,nsmul_eq_mul]
  rw [sub_le_iff_le_add,add_sub_cancel]
  exact ok.trans_eq (mul_comm _ _)

#print axioms adapt
end Config
end
end Uniform2754.Compiler.Tape
