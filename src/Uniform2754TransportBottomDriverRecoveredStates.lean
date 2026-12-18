import Uniform2754TransportBottomDriverCapReplay
import Uniform2754TransportBottomDriverObserve
namespace Uniform2754.Compiler
open ShrincsGolf OracleComp OracleSpec
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.Alias29.External.Projection
    (Trace Dig DigTab Starts frame opening askHash askSign askHash_ok askSign_ok)
open _root_.Alias29.TableRun
open _root_.Alias29.Digest (Answer)
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Short2755.Primary.RootGame.Counter92 (Salt)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 1200
set_option exponentiation.threshold 10000
attribute [local irreducible] frame Channel.digestAt Channel.signedAt
namespace Channel
variable {sz : Sizes} {D : Type} (c : Channel sz D)
    (d : Dig) (r : Starts) (T : DigTab)
variable (x : D → Label)

set_option backward.isDefEq.respectTransparency false
set_option linter.constructorNameAsVariable false
def states (p : Service sz D) (t : Raw sz Bool) (n : ℕ) (i : Fin n) :=
  observe ((p.machine t).run x i.val)

theorem states_eq (p : Service sz D) (t : Raw sz Bool) (n L : ℕ) (safe : t.Safe L) (i : Fin n) :
    states x p t n i = (cap x p t [] (fun _ => false) n L)[i.val]? := by
  rw [observed x p t [] (fun _ => false) L safe n i.val i.isLt]
  have eq (j : ℕ) : (p.machine t).run x j = (advance x p)^[j] ((t,[]),fun _ => false) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [PublicRun.run,ih,Function.iterate_succ_apply']
      rfl
  unfold states
  rw [eq]

theorem states_from_terminal (t : Raw sz Bool) (n L : ℕ) (safe : t.Safe L)
    (b : CoreState) (ok : TInv d r T b) :
    let f := c.ending d r T x t [] (fun _ => false) n L b
    states x (c.responding frame (fun z => digestAt f z.1 z.2) (signedAt f)) t n =
      states x (c.responding frame T (opening d r T)) t n := by
  funext i
  have h := c.replay_cap d r T x n L t [] (fun _ => false) b ok
  dsimp only at h
  rw [states_eq x _ t n L safe,states_eq x _ t n L safe,h]
#print axioms states_from_terminal
end Channel
end
end Uniform2754.Compiler
