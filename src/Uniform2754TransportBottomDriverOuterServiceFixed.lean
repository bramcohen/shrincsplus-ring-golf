import Uniform2754TransportBottomDriverOuterServiceFamily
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

variable (m : Width) (pos : Place) (key : Menu.Answer)
    (policy : Bottom.EnvironmentData → Calls.Request) (fuel : ℕ)
    (again : List (Owner m)) (fs : List (Visit (physicalLayout m pos)))
    {sz : Sizes} (pg : Programs sz)
    (tp : Coins) (adv : Adversary sz) (Q : ℕ)


variable (setup : SetupAt m sz)
theorem mixed_fixed (R : Table) (f : Table → ℚ)
    (bound : ∀ T out (h : Success m pos key policy T fuel out) draw,
      Retained (physicalLayout m pos) (menusAt m pos key policy T fuel out h)
        (studyAt m pos key policy T fuel out h again fs) T draw →
      f T ≤ capacity m pos key policy fuel again fs pg tp adv Q setup T out h draw) :
    (∑ U ∈ positive m pos key policy R fuel, f U) ≤
      (Q * Menu.f) * (positive m pos key policy R fuel).card := by
  refine coin_positive m pos key policy fuel again fs _ _ ?_ R
  intro T out h
  let w := physicalLayout m pos
  let a := menusAt m pos key policy T fuel out h
  let u := studyAt m pos key policy T fuel out h again fs
  let E := (w.build a u).excluded
  let cfg := setup (evidence policy T) out E
  let program (d : Fiber.Coins (Mids a)) :=
    (install w a u (retainedDraw a d) cfg.1).machine (compile pg adv tp cfg.2)
  let tests (d : Fiber.Coins (Mids a)) (i : Fin Q) := (program d).action i.val
  refine ⟨fun d x => Action.hits w E (dummy m) (tests d) x + Action.refund w E (tests d) x,?_,?_⟩
  · intro x hx U hu d hd kept
    have re := replay_data m pos key policy fuel again fs T out h x hx U
    rw [mem_inter,surroundings_mem,historyPart,part,mem_filter] at re
    rw [mem_inter,surroundings_mem,part,mem_filter] at hu
    obtain ⟨g,known,matching,sel⟩ := re hu
    let c := menusAt m pos key policy U fuel out g
    let v := studyAt m pos key policy U fuel out g again fs
    have ht : w.FromTable c v U := ⟨fun _ _ _ => rfl,fun _ _ => rfl⟩
    have ret := keeps_draw w a c u v x U matching ht sel d kept
    have eq : E = (w.build c v).excluded := fixed a (a':=c) matching.loss
    change original (w.build c v) = x at sel
    let z := setup (evidence policy U) out (w.build c v).excluded
    have hz : z = cfg := by unfold z cfg; rw [known,←eq]
    have price := bound U out g _ ret
    let p := fun i : Fin Q =>
      (((install w c v (retainedDraw a d) z.1).machine (compile pg adv tp z.2)).action i.val)
    change f U ≤ Action.hits w (w.build c v).excluded (dummy m) p (original (w.build c v)) +
      Action.refund w (w.build c v).excluded p (original (w.build c v)) at price
    unfold p at price
    rw [hz,←eq,←install_same w a c u v matching,sel] at price
    exact price
  · intro d _
    exact Action.combined w E (dummy m) (tests d) (Menu.Transport.QueueSite.card a)

#print axioms mixed_fixed
end
end Uniform2754.Compiler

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
private theorem fixed_capacity {K : Type} {n : ℕ}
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

def fixedGood (R : Table) := positive z.m z.pos z.key z.policy R z.fuel

theorem fixed_adapt (R : Table) :
    (∑ T ∈ (z.fixedGood R), z.guesses d T) ≤ ∑ T ∈ (z.fixedGood R), z.expense d T := by
  have bound := mixed_fixed z.m z.pos z.key z.policy z.fuel z.again z.fs z.pg z.tp z.adv n
    (z.service d) R (z.input d)
  have ok : (∑ T ∈ (z.fixedGood R), z.input d T) ≤ n * Menu.f * (z.fixedGood R).card := by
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
    apply fixed_capacity w (w.build a u).excluded (dummy z.m)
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

#print axioms fixed_adapt
end Config
end
end Uniform2754.Compiler.Tape

