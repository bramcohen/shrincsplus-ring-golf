import Uniform2754TransportBottomDriverOuterPositionTick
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
open Uniform2754.Calls.Wire (widen)
def site : Read Unit → Position
  | .quarter p _ _ | .half p _ _ _ | .unary p _ _ _ _ | .owner p _ _ _ => p
def locus (n : ℕ) := site (place (RequestView.parse n))
theorem positioned (m : Width) (p : Place) (E : Owner m × Coord → Finset Label)
    (r : Owner m × Coord → Bool) (n : ℕ)
    (h : ((physicalLayout m p).firstOperand E r n).isSome) :
    locus n = widen p := by
  obtain ⟨o,_,eq⟩ := points (physicalLayout m p) E r (RequestView.parse n) h
  unfold locus
  rw [eq]
  cases o <;> rfl
variable {Q : ℕ} (z : Charge Q)
def targets (T : Table) (out : Cursor (Owner z.m) (Book z.m))
    (h : Success z.m z.pos z.key z.policy T z.fuel out)
    (draw : Output (Owner z.m) → Label → Extra) :=
  let w := physicalLayout z.m z.pos
  let a := menusAt z.m z.pos z.key z.policy T z.fuel out h
  let u := studyAt z.m z.pos z.key z.policy T z.fuel out h z.again z.fs
  let t := w.build a u
  let cfg := z.setup (evidence z.policy T) out t.excluded
  let run := (install w a u draw cfg.1).machine (compile z.pg z.adv z.tp cfg.2)
  let p := fun i : Fin (Q-2) => run.action i.val
  fun i => ((p i).view (original t)).2

def target (T : Table) : Fin (Q-2) → ℕ :=
  if r : ∃ out, Success z.m z.pos z.key z.policy T z.fuel out then
    let w := physicalLayout z.m z.pos
    let a := menusAt z.m z.pos z.key z.policy T z.fuel r.choose r.choose_spec
    let u := studyAt z.m z.pos z.key z.policy T z.fuel r.choose r.choose_spec z.again z.fs
    targets z T r.choose r.choose_spec (physicalDraw w a u T)
  else fun _ => 2^512


theorem paying_at (T : Table) (i : Fin (Q-2)) (h : paying z T i) :
    locus (target z T i) = widen z.pos := by
  unfold paying at h
  unfold target
  split at h
  · rename_i hp
    rw [dif_pos hp]
    unfold ticks Action.live at h
    exact positioned z.m z.pos _ _ _ h
  contradiction
#print axioms paying_at
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
