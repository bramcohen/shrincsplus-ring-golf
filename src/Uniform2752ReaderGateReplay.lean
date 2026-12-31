import ReaderGrid2752
import Uniform2752ReaderClock

/-! One shared suffix walk on the actual destination and the replay side.
The gate must specialize the tag at the sampled opening. Its data and the
caller-supplied player coins are fixed on each exterior. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.PhysicalTag
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Windows Counter92
open OracleComp OracleSpec OracleComp.EvalDist
open Uniform2754.Compiler Uniform2754.Compiler.Tape
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Stopped Stopped.Reader Projection _root_.Alias29.TableRun
open _root_.Alias29.Contest (Programs)
open _root_.Alias29.U2754.Digest (Answer)
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (emptyCore)
open ReaderService Channel
attribute [local irreducible] frame
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 10000

variable {sz : ShrincsGolf.Sizes} {K V Ω : Type} {q : ℕ}
    (a : PhysicalTag sz K) (pg : Programs sz) (adv : ShrincsGolf.Adversary sz)
    (Δ : Ω → Deep sz K) (d : Ω → Tp (q-4)) (t : Ω → Raw sz Bool)
    (x : Ω → K × Coord → Uniform2754.Menu.Label)
    (G : Ω → Fin (2^128) → Fin (2^128) → ReaderGateOff sz K V)

/-- On a supported copy, the core-priced read at 4+i sees the very
state in the path estimate, with its issues annotated and prefix stored.
Only the tree, labels and specialized service must agree. -/
theorem replay_grid (ω : Ω) (u v : Fin (2^128))
    (hΔ : ∀ j a s, (G j a s).Δ = Δ j)
    (hk : ∀ j a s, (G j a s).sk = key a s)
    (e : Tape q) (g : Game Answer) (r : Starts) (H : DigTab)
    (ht : a.tree pg adv q = t ω) (hx : a.x = x ω)
    (same : (a.panel.schemaAt H (opening (config g) r H)).service (Panel.suffix e) =
      gridService Δ d ω) :
    let s := a.tag pg adv q
    let c := (erun (config g) r H (s.player e) q (2^40) emptyCore).1
    let o := opening (config g) r H
    Coupled pg (key u v) (gridDest Δ d t x G ω u v) (gridService Δ d ω) (t ω) (x ω)
      (gridIE Δ d t x G ω u v) (q-4) ∧
    ∀ i : Fin (q-4),
      let w := Run (gridService Δ d ω) (t ω) (x ω) i.val
      revisedExt s.policy s.pg (s.channels e) {c with otherBad := false} q
        ⟨4+i.val, by omega⟩ =
        observe (session o a.panel.back w.1, w.2) := by
  refine ⟨coupled_grid Δ d t x G pg hΔ hk ω u v, ?_⟩
  intro i
  have h := a.at_suffix pg adv q e g r H i
  dsimp only at h
  rw [same, ht, hx] at h
  exact h

end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.PhysicalTag
