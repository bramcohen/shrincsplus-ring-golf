import Uniform2754TransportBottomDriverOuterServiceAnswered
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
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External
open Projection Stopped Stopped.Reader
open _root_.Alias29.TableRun
open Windows RateAudit Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp.EvalDist
open scoped ENNReal
namespace Outer
namespace Joint
namespace Services
variable {n : ℕ} (z : Config) (U : Table) (d : Tape n) (y : z.Outcome)
    (h : z.actual U z.fuel y)
theorem clear_at (quiet : ¬1 ≤ z.guesses d U) (i : Fin n) (q : Query)
    (cont : BitVec 256 → Raw z.sz Bool) (es : History z.sz) :
    let w := z.layout
    let a := z.menus U y h
    let u := z.study U y h
    let x := original (w.build a u)
    let drv := Adaptive.machineView d z U y h
    drv.state i.val = (.ask q cont,es) →
    Clears w a u x q (publicSet (z.cfg U y h).1.grant es) := by
  intro w a u x drv e
  let f := z.cfg U y h
  let draw := physicalDraw w a u U
  let t := compile z.pg z.adv z.tp f.2
  let act := z.tests d U y h draw i
  have hv : (act.view x).1 = publicSet f.1.grant es := by
    have he : (act.view x).1 = publicSet f.1.grant (drv.state i.val).2 :=
      released w a u draw (taped f.1 (gate w) d) t x i.val
    rw [he,e]
  have ha : (act.view x).2 = addr q := by
    change request (drv.state i.val) = addr q
    rw [e]
    rfl
  intro o ho
  rw [recognized_iff]
  refine ⟨ho.1,ho.2.1,?_,ho.2.2.symm⟩
  cases ht : w.firstMissing a u (publicSet f.1.grant es) (w.read o) with
  | none => rfl
  | some j =>
    exfalso
    apply quiet
    rw [z.guess_eq d U y h]
    have clash : Action.Clash w act a u x := ⟨o,ho.1,ha.trans ho.2.2,by rw [hv,ht];rfl⟩
    exact Action.single w (w.build a u).excluded (dummy z.m) (z.tests d U y h draw) _ i
      (Action.clash_hit w (dummy z.m) _ a u _ (admitted _) clash)
#print axioms clear_at
end Services
namespace Services
variable {sz : Sizes} {n : ℕ} (c : Common sz) (ss : Place → Spec sz) (U : Table) (d : Tape n)

theorem recreate (p : Place) (y : (row c ss U d p).Outcome)
    (h : (row c ss U d p).actual U (ss p).fuel y) (j : ℕ) (hj : j ≤ n) :
    (Adaptive.machineView d (row c ss U d p) U y h).state j = snapshot c ss U d j := by
  let z := core c (ss p) p
  exact reproduced (p:=p) (z.menus U y h) (z.study U y h) U (z.cfg U y h).1 d
    c.choice c.fallback (panel c ss U d) (recorded c (ss p) p U d y h) c.tree j hj
#print axioms recreate
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
