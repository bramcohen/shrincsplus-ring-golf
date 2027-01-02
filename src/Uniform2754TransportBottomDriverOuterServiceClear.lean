import Uniform2754TransportBottomDriverOuterServiceCopied
namespace Uniform2754.Compiler.Tape
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins execute)
open scoped Classical
open Finset
noncomputable section
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
section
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
variable {sz : Sizes} {n : ℕ} {m : Width} {p : Place}
    {A : Type} {K : Type} (a : Owner m → Accepted) (u : Setup (Owner m) A) (U V : Table)
    (H : Hash)
theorem answered (safe : AgreesOff (physicalLayout m p) U (patch U V p) a u)
    (ht : (physicalLayout m p).FromTable a u U)
    (q : Query) (consistent : ∀ k : Menu.Transport.Cell, addr q = k.val → H q = BitVec.ofFin (V k))
    (r : Owner m × Coord → Bool) (hr : Forward r)
    (clear : let w := physicalLayout m p; Clears w a u (original (w.build a u)) q r)
    (other : BitVec 256)
    (unseen : let w := physicalLayout m p; (∀ o, ¬Matches w a u (original (w.build a u)) q o) → other = H q) :
    let w := physicalLayout m p
    resolver w a u (physicalDraw w a u U) (PublicRun.visible (original (w.build a u)) r) q other = H q := by
  intro w
  rw [resolver,available_eq]
  split
  · rename_i e
    have seen := e.choose_spec
    have cl : ∀ j, chosen a j = e.choose → r j = true := by
      intro j hj
      rw [← hj] at seen
      exact hr j (w.clear_inputs a u r j seen.2.1 seen.2.2.1)
    rw [recognized_iff] at seen
    have sv := w.saved_answer a u U ht seen.1
    have he := safe _ (fun h => h.2 _ (.inl ⟨e.choose,seen.1,rfl⟩) rfl)
    rw [patch,if_pos (owner_eq (key_local m a u e.choose))] at he
    rw [stored,supplied_eq w a u r _ cl,physicalDraw,←sv,Layout.answer,fill_eq]
    rw [consistent ((w.build a u).cell (original (w.build a u)) (w.read e.choose)) seen.2.2.2.symm,he]
  · rename_i none
    exact unseen (fun o ho => none ⟨o,clear o ho⟩)
#print axioms answered
end Services
namespace Services
variable {sz : Sizes} {n : ℕ} {m : Width} {p : Place}
    {A : Type} (a : Owner m → Accepted) (u : Setup (Owner m) A) (U : Table)
    (s : Service sz (Owner m × Coord)) (d : Tape n)
    (choice : Route sz) (fallback : Replies sz) (parts : Panel sz)
theorem reproduced (included : parts p = some (portion m p a u U s d)) (t : Raw sz Bool)
    (j : ℕ) (hj : j ≤ n) :
    (actual m p a u U s d choice fallback parts t).state j =
    ((joined fallback choice parts).driver t).state j := by
  let w := physicalLayout m p
  let x := original (w.build a u)
  let g := installed m p a u U s d choice fallback parts
  let l := actual m p a u U s d choice fallback parts t
  induction j with
  | zero => rfl
  | succ i ih =>
    rw [Run.next,Run.next,←ih (by omega)]
    apply Run.next_eq
    have hlen : (l.state i).2.length < n := lt_of_le_of_lt (current g t x i).1 hj
    have eq : l.view i = grantView s.grant (l.state i) x :=
      revealed w a u (physicalDraw w a u U) (taped (suppliedService m p s choice fallback parts)
        (gate w) d) t x i
    unfold l at eq
    rw [eq]
    exact stepAt m p a u U s d choice fallback parts included _ hlen _
#print axioms reproduced
end Services

end Joint
end Outer
end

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
