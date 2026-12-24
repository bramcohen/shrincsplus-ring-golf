import Uniform2754TransportBottomDriverOuterServiceActive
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
variable {sz : Sizes} (pg : Programs sz) (sk : SecretKey) (H : Hash)
    (z : Replies sz) (s : Session sz)
theorem aligned (saved : ∀ q v, cached q s.2 = some v → v = H q)
    (read : ∀ q t es, s = (.ask q t,es) → cached q es = none → z.read es q = H q)
    (sign : ∀ m t es, s = (.sign m t,es) → z.sign es m = evalWithAnswerFn H (pg .sign (sk,m)))
    (x : View Empty) :
    z.plain.next s x = honest pg sk H s := by
  rcases s with ⟨p,es⟩
  cases p with
  | done => rfl
  | sign m t =>
    simp only [Service.next,Replies.plain,honest,sign m t es rfl]
  | ask q t =>
    have e : (cached q es).getD (z.read es q) = H q := by
      cases h : cached q es with
      | some v => exact saved q v h
      | none => exact read q t es rfl h
    simp only [Service.next,Replies.plain,honest,e]
end Services
namespace Services
variable {sz : Sizes} {n : ℕ} (c : Common sz) (ss : Place → Spec sz) (U : Table) (d : Tape n)

variable (sk : SecretKey) (H : Hash)
def played (j : ℕ) := (Compiler.real c.pg sk H (response c ss U d).plain c.tree j).1
structure OutsideOK : Prop where
  read : ∀ (i : Fin n), snapshot c ss U d i.val = played c ss U d sk H i.val →
    ∀ q t es, snapshot c ss U d i.val = (.ask q t,es) → cached q es = none →
      ¬inside c ss U q → c.fallback.read es q = H q
  sign : ∀ (i : Fin n), snapshot c ss U d i.val = played c ss U d sk H i.val →
    ∀ m t es, snapshot c ss U d i.val = (.sign m t,es) →
      (response c ss U d).sign es m = evalWithAnswerFn H (c.pg .sign (sk,m))
theorem play_next (j : ℕ) :
    played c ss U d sk H (j+1) = honest c.pg sk H (played c ss U d sk H j) := by
  unfold played Compiler.real
  rw [Compiler.walk_step]
  rfl
theorem replay_all (b V : Table) (cp : Coupled c ss U d V) (ok : MenuConsistent c ss H V)
    (calm : quiet c ss U d b) (ext : OutsideOK c ss U d sk H) (j : ℕ) (le : j ≤ n) :
    snapshot c ss U d j = played c ss U d sk H j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have e := ih (by omega)
    rw [play_next,←e]
    apply aligned c.pg sk H (response c ss U d) (snapshot c ss U d j) _ _ _ ((answers c ss d U).view j)
    · rw [e]
      exact cache_true c.pg sk H (response c ss U d).plain c.tree j
    · intro q t es h fresh
      exact reads c ss U d b calm V H cp ok ⟨j,le⟩ q t es h fresh (ext.read ⟨j,le⟩ e q t es h fresh)
    exact ext.sign ⟨j,le⟩ e
#print axioms replay_all
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
