import Uniform2754TransportBottomDriverOuterPositionTrace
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
namespace Adaptive
variable {P : Type} [Fintype P] [DecidableEq P] {n : ℕ} (ok : P → Finset Table)
    (z : P → (P → Table) → Config) (blank : Table) (d : Tape n)

def price (r : P → Table) (i : Fin n) :=
  if ∃ p, debit ok z blank d p r i then Probe.ceiling else 0
theorem togetherAt (r : P → Table) (trace : Fin n → ℕ) (same : SameTrace ok z blank d r trace)
    (distinct : Function.Injective fun p => (frozen z blank p r).pos) :
    (∑ p, rent ok z blank d p r) ≤ ∑ i, price ok z blank d r i := by
  have nn : 0 ≤ Probe.ceiling := Action.middlePair.ni
  refine le_trans ?_ (one_per_tick Probe.ceiling (fun p i => debit ok z blank d p r i)
    (unique ok z blank d r trace same distinct) (price ok z blank d r) ?_ ?_)
  · apply sum_le_sum
    intro p _
    rw [rent]
    split
    · rename_i live
      apply atPrice
      · intro i; split; exact nn; exact le_rfl
      intro i a e
      rw [if_pos (show debit ok z blank d p r i from ⟨live,a,e⟩)]
    exact sum_nonneg (fun i _ => by split; exact nn; exact le_rfl)
  · intro i; unfold price; split; exact nn; exact le_rfl
  intro p i h
  rw [price,if_pos (show ∃ p, debit ok z blank d p r i from ⟨p,h⟩)]
theorem adaptive_mean (k : P → Prop) (aligned : ∀ p r, (z p r).good = ok p)
    (traces : ∀ r, vector ok r = k → ∃ trace, SameTrace ok z blank d r trace)
    (distinct : ∀ r, Function.Injective fun p => (frozen z blank p r).pos) :
    (∑ r ∈ fiber (vector ok) k, loss ok z blank d r) / (fiber (vector ok) k).card ≤
      (∑ r ∈ fiber (vector ok) k, ∑ i, price ok z blank d r i) / (fiber (vector ok) k).card := by
  refine conditional ok k (loss ok z blank d) (fun r => ∑ i, price ok z blank d r i) ?_
  refine (atMost ok z blank d k aligned).trans ?_
  apply RootGame.mono
  intro r
  unfold only
  split
  · rename_i h
    obtain ⟨trace,same⟩ := traces r h
    exact togetherAt ok z blank d r trace same (distinct r)
  exact le_rfl
end Adaptive
end Joint
end Outer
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
variable {sz : Sizes} {D : Type} (srv : Service sz D) (t : Raw sz Bool) (x : D → Label)
def code : Event sz → ℕ
  | .read q _ => addr q
  | .issue .. => 2^512
def record (n : ℕ) := (((srv.machine t).run x n).1.2.reverse.map code)
theorem more (es : History sz) (e : Event sz) :
    ((e :: es).reverse.map code) = es.reverse.map code ++ [code e] := by
  rw [List.reverse_cons,List.map_append]; rfl
theorem next_code (j : ℕ) (s : Session sz × (D → Bool))
    (h : Active s.1.1 → s.1.2.length = j) :
    let pre := s.1.2.reverse.map code
    let post := ((srv.machine t).step x s).1.2.reverse.map code
    (post = pre ∧ request s.1 = 2^512) ∨
      (post = pre ++ [request s.1] ∧ pre.length = j) := by
  rcases s with ⟨⟨b,es⟩,r⟩
  cases b with
  | done => exact Or.inl ⟨rfl,rfl⟩
  | ask | sign =>
    right
    constructor
    · exact more es _
    · change (es.reverse.map code).length = j
      rw [List.length_map,List.length_reverse]
      exact h trivial
theorem append_code (j : ℕ) :
    let a := ((srv.machine t).action j).view x
    (record srv t x (j+1) = record srv t x j ∧ a.2 = 2^512) ∨
      (record srv t x (j+1) = record srv t x j ++ [a.2] ∧ (record srv t x j).length = j) :=
  next_code srv t x j _ (current srv t x j).2
theorem address_of (j n : ℕ) (hj : j < n)
    (live : (((srv.machine t).action j).view x).2 ≠ 2^512) :
    (record srv t x n)[j]? = some (((srv.machine t).action j).view x).2 := by
  induction n, hj using Nat.le_induction with
  | base =>
    rcases append_code srv t x j with h | ⟨h,len⟩
    · exact (live h.2).elim
    rw [h,List.getElem?_append_right len.le,len,Nat.sub_self]
    rfl
  | succ k hk ih =>
    rcases append_code srv t x k with h | ⟨h,len⟩
    · rwa [h.1]
    rw [h,List.getElem?_append_left (by rw [len]; omega)]
    exact ih
end Joint
end Outer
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
namespace Adaptive
variable {P : Type} [Fintype P] [DecidableEq P] {n : ℕ} (ok : P → Finset Table)
    (z : P → (P → Table) → Config) (blank : Table) (d : Tape n)

variable (c : Config) (T : Table) (y : c.Outcome) (h : c.actual T c.fuel y)
def completed :=
  let w := c.layout
  let m := c.menus T y h
  let u := c.study T y h
  let b := c.cfg T y h
  let d' := physicalDraw w m u T
  record (install w m u d' (taped b.1 (gate w) d)) (compile c.pg c.adv c.tp b.2)
    (original (w.build m u)) n
theorem recorded (i : Fin n) (a : ℕ) (paid : probe d c T i a) :
    ∃ y, ∃ h : c.actual T c.fuel y, (completed d c T y h)[i.val]? = some a := by
  obtain ⟨y,h,live,eq⟩ := paid
  refine ⟨y,h,?_⟩
  have good : a ≠ 2^512 := by
    intro bad
    unfold Action.live at live
    rw [eq,bad] at live
    exact silent _ _ _ live
  rw [←eq] at good ⊢
  unfold completed
  exact address_of _ _ _ _ _ i.isLt good
theorem synchronized (r : P → Table) (log : List ℕ)
    (all : ∀ p, r p ∈ ok p → ∀ y h, completed d (frozen z blank p r) (r p) y h = log) :
    SameTrace ok z blank d r (fun i => (log[i.val]?).getD (2^512)) := by
  intro p hp i a ha
  obtain ⟨y,h,eq⟩ := recorded _ _ _ _ _ ha
  rw [all p hp y h] at eq
  simp only [eq,Option.getD_some]
theorem from_logs (k : P → Prop) (aligned : ∀ p r, (z p r).good = ok p)
    (traces : ∀ r, vector ok r = k → ∃ log, ∀ p, r p ∈ ok p → ∀ y h, completed d (frozen z blank p r) (r p) y h = log)
    (distinct : ∀ r, Function.Injective fun p => (frozen z blank p r).pos) :
    (∑ r ∈ fiber (vector ok) k, loss ok z blank d r) / (fiber (vector ok) k).card ≤
      (∑ r ∈ fiber (vector ok) k, ∑ i, price ok z blank d r i) / (fiber (vector ok) k).card := by
  refine adaptive_mean ok z blank d k aligned ?_ distinct
  intro r h
  obtain ⟨log,all⟩ := traces r h
  exact ⟨_,synchronized ok z blank d r log all⟩
end Adaptive
end Joint
end Outer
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
structure Run where
  sz : Sizes
  D : Type
  srv : Service sz D
  pg : Raw sz Bool
  x : D → Label
namespace Run
variable (u : Run)
def history (n : ℕ) := record u.srv u.pg u.x n
def state (i : ℕ) := ((u.srv.machine u.pg).run u.x i).1
def view (i : ℕ) := PublicRun.visible u.x ((u.srv.machine u.pg).merge ((u.srv.machine u.pg).run u.x i))
theorem next (i : ℕ) : u.state (i+1) = u.srv.next (u.state i) (u.view i) := rfl

def compatible {sz : Sizes} {D H : Type} (a : Service sz D) (b : Service sz H)
    (s : Session sz) (x : View D) (y : View H) : Prop :=
  match s.1 with
  | .done _ => True
  | .ask q _ => cached q s.2 = none → a.answer s.2 q x = b.answer s.2 q y
  | .sign m _ => a.sign s.2 m x = b.sign s.2 m y
theorem next_eq {sz : Sizes} {D H : Type} (a : Service sz D) (b : Service sz H)
    (s : Session sz) (x : View D) (y : View H)
    (ok : compatible a b s x y) : a.next s x = b.next s y := by
  rcases s with ⟨c,es⟩
  cases c with
  | done => rfl
  | sign m g =>
    change a.sign es m x = b.sign es m y at ok
    simp only [Service.next,ok]
  | ask q g =>
    change cached q es = none → a.answer es q x = b.answer es q y at ok
    have same : (cached q es).getD (a.answer es q x) = (cached q es).getD (b.answer es q y) := by
      cases h : cached q es
      · rw [ok h]
      rfl
    simp only [Service.next,same]
theorem shared {sz : Sizes} {D H : Type} (a : Service sz D) (b : Service sz H)
    (t : Raw sz Bool) (x : D → Label) (y : H → Label) (n : ℕ)
    (ok : ∀ i < n, let l : Run := ⟨sz,D,a,t,x⟩; let r : Run := ⟨sz,H,b,t,y⟩
      l.state i = r.state i → compatible a b (l.state i) (l.view i) (r.view i)) :
    record a t x n = record b t y n := by
  let l : Run := ⟨sz,D,a,t,x⟩
  let r : Run := ⟨sz,H,b,t,y⟩
  have same (i : ℕ) (h : i ≤ n) : l.state i = r.state i := by
    induction i with
    | zero => rfl
    | succ j ih =>
      have prev := ih (by omega)
      rw [next,next,←prev]
      exact next_eq _ _ _ _ _ (ok j h prev)
  exact congrArg (fun s : Session sz => s.2.reverse.map code) (same n le_rfl)
end Run
end Joint
end Outer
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
namespace Run
def Meets (u v : Run) (n : ℕ) : Prop :=
  ∃ (sz : Sizes) (D H : Type) (a : Service sz D) (b : Service sz H)
    (t : Raw sz Bool) (x : D → Label) (y : H → Label),
    u = ⟨sz,D,a,t,x⟩ ∧ v = ⟨sz,H,b,t,y⟩ ∧
    ∀ i < n, let l : Run := ⟨sz,D,a,t,x⟩; let r : Run := ⟨sz,H,b,t,y⟩
      l.state i = r.state i → compatible a b (l.state i) (l.view i) (r.view i)
theorem same {u v : Run} {n : ℕ} (h : Meets u v n) : u.history n = v.history n := by
  obtain ⟨_,_,_,a,b,t,x,y,rfl,rfl,ok⟩ := h
  exact shared a b t x y n ok
end Run
namespace Adaptive
variable {P : Type} [Fintype P] [DecidableEq P] {n : ℕ} (ok : P → Finset Table)
    (z : P → (P → Table) → Config) (blank : Table) (d : Tape n)

variable (c : Config) (T : Table) (y : c.Outcome) (h : c.actual T c.fuel y)
def machineView :=
  let w := c.layout
  let m := c.menus T y h
  let u := c.study T y h
  let b := c.cfg T y h
  let d' := physicalDraw w m u T
  Run.mk c.sz (Owner c.m × Coord) (install w m u d' (taped b.1 (gate w) d)) (compile c.pg c.adv c.tp b.2)
    (original (w.build m u))

theorem from_calls (k : P → Prop) (aligned : ∀ p r, (z p r).good = ok p)
    (traces : ∀ r, vector ok r = k → ∃ ref, ∀ p, r p ∈ ok p → ∀ y h, Run.Meets (machineView d (frozen z blank p r) (r p) y h) ref n)
    (distinct : ∀ r, Function.Injective fun p => (frozen z blank p r).pos) :
    (∑ r ∈ fiber (vector ok) k, loss ok z blank d r) / (fiber (vector ok) k).card ≤
      (∑ r ∈ fiber (vector ok) k, ∑ i, price ok z blank d r i) / (fiber (vector ok) k).card := by
  refine from_logs ok z blank d k aligned ?_ distinct
  intro r hr
  obtain ⟨ref,all⟩ := traces r hr
  exact ⟨ref.history n,fun p hp y h => Run.same (all p hp y h)⟩
end Adaptive
end Joint
end Outer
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
variable {E I : Type} [Fintype E] [Fintype I]
theorem lift_row (x : E → Scene) (y : E × I → Scene)
    (linked : ∀ e i, (y (e,i)).z = (x e).z)
    (Q : ℕ) (a : ∀ t, PhysicalData y Q t) (t : InputAt (E × I)) :
    (tablesOf y Q a t).cfg.good = (x t.1.1).z.good :=
  (keepSet y Q a t).trans (congrArg Config.good (linked t.1.1 t.1.2))
open Strong2754.Fresh
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency true
theorem attached_z (s : Scene) (i : FibTab) : (Strong2754.Fresh.attach s i).z = s.z := by
  cases s
  rfl
theorem fresh_z (x : E → Scene) (e : E) (i : FibTab) : (freshScenes x (e,i)).z = (x e).z := by
  exact attached_z (x e) i
theorem good_projection (x : E → Scene) (Q : ℕ) (a : ∀ t, PhysicalData (freshScenes x) Q t) :
    ∀ t, (tablesOf (freshScenes x) Q a t).cfg.good = (x t.1.1).z.good :=
  lift_row x (freshScenes x) (fresh_z x) Q a
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
