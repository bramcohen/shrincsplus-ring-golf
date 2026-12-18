import Uniform2754TransportBottomDriverRetained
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

namespace Charge
variable (z : Charge Q)
def expense (T : Table) (out : Cursor (Owner z.m) (Book z.m))
    (h : Success z.m z.pos z.key z.policy T z.fuel out)
    (draw : Output (Owner z.m) → Label → Extra) :=
  let w := physicalLayout z.m z.pos
  let a := menusAt z.m z.pos z.key z.policy T z.fuel out h
  let u := studyAt z.m z.pos z.key z.policy T z.fuel out h z.again z.fs
  let t := w.build a u
  let cfg := z.setup (evidence z.policy T) out t.excluded
  let run := (install w a u draw cfg.1).machine (compile z.pg z.adv z.tp cfg.2)
  let p := fun i : Fin (Q-2) => run.action i.val
  Action.bill w t.excluded p (original t)

def bill (T : Table) :=
  if r : ∃ out, Success z.m z.pos z.key z.policy T z.fuel out then
    let w := physicalLayout z.m z.pos
    let a := menusAt z.m z.pos z.key z.policy T z.fuel r.choose r.choose_spec
    let u := studyAt z.m z.pos z.key z.policy T z.fuel r.choose r.choose_spec z.again z.fs
    z.expense T r.choose r.choose_spec (physicalDraw w a u T)
  else 0

private theorem rent_eq {K : Type} (w : Layout K) (E : K × Coord → Finset Label)
    (b c : Layout.Action (K × Coord)) (x : K × Coord → Label)
    (eq : b.view x = c.view x) : Action.rent w E b x = Action.rent w E c x := by
  have h : Action.live w E b x ↔ Action.live w E c x := by rw [Action.live,Action.live,eq]
  unfold Action.rent Probe.rent
  by_cases l : Action.live w E b x
  · rw [if_pos l,if_pos (h.mp l)]
  rw [if_neg l,if_neg (mt h.mpr l)]

theorem stable (T : Table) (out : Cursor (Owner z.m) (Book z.m))
    (h : Success z.m z.pos z.key z.policy T z.fuel out)
    (draw : Output (Owner z.m) → Label → Extra)
    (ret : Retained (physicalLayout z.m z.pos) (menusAt z.m z.pos z.key z.policy T z.fuel out h)
      (studyAt z.m z.pos z.key z.policy T z.fuel out h z.again z.fs) T draw) :
    z.bill T = z.expense T out h draw := by
  have r : ∃ out, Success z.m z.pos z.key z.policy T z.fuel out := ⟨out,h⟩
  rw [bill,dif_pos r]
  have ho : out = r.choose := Option.some.inj (h.1.symm.trans r.choose_spec.1)
  subst out
  let w := physicalLayout z.m z.pos
  let a := menusAt z.m z.pos z.key z.policy T z.fuel r.choose h
  let u := studyAt z.m z.pos z.key z.policy T z.fuel r.choose h z.again z.fs
  let t := w.build a u
  let cfg := z.setup (evidence z.policy T) r.choose t.excluded
  let p := compile z.pg z.adv z.tp cfg.2
  dsimp only [expense,Action.bill]
  apply sum_congr rfl
  intro i _
  have eq := retained_run w a u T draw cfg.1 p ret i.val
  apply rent_eq
  simp only [PublicRun.action]
  rw [eq]
  rfl

def full : Joint Q where
  toCharge := z
  extra T := ((Q-2 : ℕ) : ℚ)*Menu.f - z.bill T
  spare := by
    intro T out h draw w a u t cfg run p ret
    exact le_of_eq (congrArg (fun y => ((Q-2 : ℕ) : ℚ)*Menu.f - y) (z.stable T out h draw ret))

theorem dynamic :
    (∑ T ∈ successes z.m z.pos z.key z.policy z.fuel, z.f T) ≤
      ∑ T ∈ successes z.m z.pos z.key z.policy z.fuel, z.bill T := by
  let s := successes z.m z.pos z.key z.policy z.fuel
  let e := ((Q-2 : ℕ) : ℚ) * Menu.f
  have a : (∑ T ∈ s, (z.f T + (e - z.bill T))) ≤ e * s.card := z.full.price
  rw [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_comm _ e] at a
  rw [←add_sub_assoc,sub_le_iff_le_add,add_comm (∑ T ∈ s, z.f T)] at a
  exact le_of_add_le_add_left a

#print axioms dynamic
end Charge
end
end Uniform2754.Compiler
