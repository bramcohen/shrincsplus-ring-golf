import Uniform2754TransportBottomDriverEvent
import Uniform2754TransportBottomDriverJoint
namespace Uniform2754.Compiler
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

variable (m : Width) (pos : Place) (key : Menu.Answer)
    (policy : Bottom.EnvironmentData → Calls.Request) (fuel : ℕ)
    (again : List (Owner m)) (fs : List (Visit (physicalLayout m pos)))
    {sz : Sizes} (pg : Programs sz)
    (tp : Coins) (adv : Adversary sz) (Q : ℕ)


variable (setup : SetupAt m sz)

variable (sk : SecretKey) (oracle : Table → Hash)

def Lost (T : Table) : Prop :=
  ∀ out (h : Success m pos key policy T fuel out),
    let w := physicalLayout m pos
    let a := menusAt m pos key policy T fuel out h
    let u := studyAt m pos key policy T fuel out h again fs
    let z := setup (evidence policy T) out (w.build a u).excluded
    let H := oracle T
    let t := compile pg adv tp z.2
    let x := original (w.build a u)
    let r := execute H tp (count (after pg sk adv) 0) 0
    Consistent H T ∧ evalWithAnswerFn H (pg .keygen sk) = some z.2 ∧
    3 ≤ calls H (pg .keygen sk) ∧ (∀ msg, 1 ≤ calls H (pg .sign (sk,msg))) ∧
    (r.1 = true ∧ r.2 ≤ Q) ∧
    ∀ draw, Retained w a u T draw →
      let srv := install w a u draw z.1
      (∀ i : Fin (Q-2), real pg sk H srv t i.val = (srv.machine t).run x i.val →
        Outside w a u draw z.1 pg sk H t (real pg sk H srv t i.val)) ∧
      ((srv.machine t).run x (Q-2)).1 ≠ (.done true,(Raw.eval H pg sk t).2.2.reverse)

theorem lost_price (f : Table → ℚ) (one : ∀ T, f T ≤ 1)
    (lost : ∀ T, 0 < f T → Lost m pos key policy fuel again fs pg tp adv Q setup sk oracle T) :
    (∑ U ∈ successes m pos key policy fuel, f U) ≤
      ((Q-2 : ℕ) * Menu.f) * (successes m pos key policy fuel).card := by
  apply event_price m pos key policy fuel again fs pg tp adv (Q-2) setup f one
  intro T out h draw ret positive
  obtain ⟨cons,kg,floor,low,win,rest⟩ := lost T positive out h
  obtain ⟨good,diff⟩ := rest draw ret
  let w := physicalLayout m pos
  let a := menusAt m pos key policy T fuel out h
  let u := studyAt m pos key policy T fuel out h again fs
  let z := setup (evidence policy T) out (w.build a u).excluded
  have ht : w.FromTable a u T := ⟨fun _ _ _ => rfl,fun _ _ => rfl⟩
  exact (installed_transfer w a u draw z.1 pg sk (oracle T) T tp adv z.2 cons ht ret
    kg floor low Q win good).resolve_left diff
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

end Charge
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

variable (m : Width) (pos : Place) (key : Menu.Answer)
    (policy : Bottom.EnvironmentData → Calls.Request) (fuel : ℕ)
    (again : List (Owner m)) (fs : List (Visit (physicalLayout m pos)))
    {sz : Sizes} (pg : Programs sz)
    (tp : Coins) (adv : Adversary sz) (Q : ℕ)


variable (setup : SetupAt m sz)
def capacity (T : Table) (out : Cursor (Owner m) (Book m))
    (h : Success m pos key policy T fuel out) (draw : Output (Owner m) → Label → Extra) : ℚ :=
  let w := physicalLayout m pos
  let a := menusAt m pos key policy T fuel out h
  let u := studyAt m pos key policy T fuel out h again fs
  let z := setup (evidence policy T) out (w.build a u).excluded
  let run := (install w a u draw z.1).machine (compile pg adv tp z.2)
  let p := fun i : Fin Q => run.action i.val
  Action.hits w (w.build a u).excluded (dummy m) p (original (w.build a u)) +
    Action.refund w (w.build a u).excluded p (original (w.build a u))

theorem mixed_price (f : Table → ℚ)
    (bound : ∀ T out (h : Success m pos key policy T fuel out) draw,
      Retained (physicalLayout m pos) (menusAt m pos key policy T fuel out h)
        (studyAt m pos key policy T fuel out h again fs) T draw →
      f T ≤ capacity m pos key policy fuel again fs pg tp adv Q setup T out h draw) :
    (∑ U ∈ successes m pos key policy fuel, f U) ≤
      (Q * Menu.f) * (successes m pos key policy fuel).card := by
  apply coin_global m pos key policy fuel again fs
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
end
end Uniform2754.Compiler
