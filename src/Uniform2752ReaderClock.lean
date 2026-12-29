import Uniform2752ReaderReplay
import Uniform2752ReaderPanel

/-! One physical preparation gives a timed reader tag before starts and
options are sampled. At terminal replay the state at step 4+i is computed
from the suffix service at step i, including its exact release flags. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Windows RateAudit Counter92
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (emptyCore)
open Uniform2754.Compiler Uniform2754.Compiler.Tape
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB
open Stopped Stopped.Reader Projection _root_.Alias29.TableRun
open _root_.Alias29.Contest (Programs)
open _root_.Alias29.U2754.Digest (Answer)
open ReaderService Channel
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 10000
attribute [local irreducible] frame

structure PhysicalTag (sz : ShrincsGolf.Sizes) (K : Type) where
  v : Scan
  quiet : v.oth = pure false
  panel : Panel sz K
  x : K × Coord → Uniform2754.Menu.Label
  cls : Classifier (enlarged sz) K
  coins : Coins
  pk : ShrincsGolf.PublicKey

namespace PhysicalTag
variable {sz : ShrincsGolf.Sizes} {K : Type} (a : PhysicalTag sz K)
    (pg : Programs sz) (adv : ShrincsGolf.Adversary sz) (q : ℕ)

def tree := pad padding 3115008 (compile pg (underCap adv q) a.coins a.pk)

theorem safe (L : ℕ) (h : permitted q L) : (encodedTree (a.tree pg adv q)).Safe L :=
  unpack_safe _ _ (pad_safe _ _ _ (under_safe pg a.coins adv a.pk q L h))

def tag : ServiceTag q :=
  ServiceTag.clocked padding a.x a.cls (encodedTree (a.tree pg adv q)) (a.safe pg adv q)
    a.panel.base a.panel.partialAnswer

def slot : Slot q := ⟨a.v, a.quiet, some (a.tag pg adv q)⟩

theorem paid : ∃ s, (a.slot pg adv q).service = some s ∧ s.Four :=
  ⟨_, rfl, ServiceTag.clocked_four padding_unframed a.x a.cls _ (a.safe pg adv q)
    a.panel.base a.panel.partialAnswer⟩

theorem at_suffix (d : Tape q) (g : Game Answer) (r : Starts) (H : DigTab) (i : Fin (q-4)) :
    let s := a.tag pg adv q
    let c := (erun (config g) r H (s.player d) q (2^40) emptyCore).1
    let o := opening (config g) r H
    let p := (a.panel.schemaAt H o).service (Panel.suffix d)
    let w := (p.machine (a.tree pg adv q)).run a.x i.val
    revisedExt s.policy s.pg (s.channels d) {c with otherBad := false} q
        ⟨4+i.val, by omega⟩ =
      observe (session o a.panel.back w.1, w.2) := by
  dsimp only
  rw [(a.tag pg adv q).replay d g r H]
  exact congrArg (fun v => observe v)
    ((a.panel.specializes H (opening (config g) r H) d).synchronize (a.tree pg adv q) a.x i.val)

end PhysicalTag
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
