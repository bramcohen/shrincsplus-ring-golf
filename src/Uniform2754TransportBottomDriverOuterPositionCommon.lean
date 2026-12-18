import Uniform2754TransportBottomDriverOuterPositionRecorded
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
#print axioms shared
end Run
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
