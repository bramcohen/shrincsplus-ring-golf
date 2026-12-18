import Uniform2754TransportBottomDriverMiddleReadout
import Uniform2754TransportBottomDriverUnderExact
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
namespace Config
variable (z : Config) {n : ℕ} (d : Tape n) (T : Table) (out : z.Outcome)
    (h : z.actual T z.fuel out)

open Channel
open Short2755.Primary.RootGame.Alias29.External.Projection (Dig DigTab Starts frame opening)
open _root_.Alias29.TableRun
variable (c : Channel z.sz (Owner z.m × Coord)) (δ : Dig) (r : Starts) (H : DigTab)
theorem under_readout (b : CoreState) (ok : TInv δ r H b) (adv : Adversary z.sz)
    (cut : z.adv = underCap adv n) (L : ℕ)
    (perm : Short2755.Primary.RootGame.Alias29.External.Stopped.permitted n L)
    (source : (z.cfg T out h).1 = c.responding frame H (opening δ r H)) :
    let w := z.layout
    let a := z.menus T out h
    let u := z.study T out h
    let pg := compile z.pg z.adv z.tp (z.cfg T out h).2
    let draw := physicalDraw w a u T
    let f := (wrapped w a u draw (gate w) d c).ending δ r H (original (w.build a u)) pg [] (fun _ => false) n L b
    let R := middleReward w a u draw pg (gate w) d c
    let y := {f with otherBad := false}
    z.outputs d T = flag (R.hit y) ∧
    R.fee y = ENNReal.ofReal (z.expense d T : ℝ) := by
  intro w a u pg draw f R y
  have safe : pg.Safe L := by
    dsimp only [pg]
    rw [cut]
    exact under_safe _ _ _ _ _ _ perm
  have he := middle_eq w a u draw pg (gate w) d c δ r H L safe b ok
  rw [outputs,expense,z.get_eq T out h,z.get_eq T out h]
  dsimp only
  rw [source]
  refine ⟨?_,he.2⟩
  change 1 - survival w a u draw (c.responding frame H (opening δ r H)) pg (gate w) d n = flag (R.hit y)
  rw [he.1]
  unfold survival flag
  simp only [show ∀ i : Fin n, i.val < n from fun i => i.isLt,true_implies]
  split
  · rename_i e
    rw [if_neg (not_exists.mpr e),sub_self]
  · rename_i e
    rw [if_pos (not_not.mp (mt not_exists.mp e)),sub_zero]

#print axioms under_readout
end Config
end
end Uniform2754.Compiler.Tape
