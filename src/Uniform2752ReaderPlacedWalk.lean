import Uniform2752ReaderLogInputs
import Uniform2752ReaderLogAgreement
import Uniform2752ReaderPlaced

/-! A single placement supplies the table-side hypotheses of coupling
and the initial padding response for the priced walk. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Windows RateAudit Finset Counter92
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open CellChoice.Build KeyTail Final2754 Final2754P.Interval
open Stopped Stopped.Reader Projection _root_.Alias29.TableRun
open Uniform2754.Compiler Uniform2754.Compiler.Tape
open _root_.Uniform2752.Reader.Prep
open _root_.Uniform2752.Reuse.Mask
open _root_.Alias29.U2754.Images (RawTable)
open _root_.Alias29.U2752
open _root_.Alias29.Contest (machinePrograms)
open Strong2754.Physical (decoderP)


open ReaderService
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ind)
attribute [local irreducible] frame
open _root_.Alias29.U2754.DigestP (Carry)
open _root_.Alias29.U2754.Digest (Answer)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open ShrincsGolf (Query Hash SecretKey)

namespace FourLeaf
open ReaderService.Panel

variable {V : Type} (p : FourLeaf V) (a : ShrincsGolf.Adversary SignerLog.sub.sizes)
    (g : Game Answer) {q : ℕ} (u : ReaderAtom q) (sk : SecretKey) (T : Hash)

def PlacedAt : Prop :=
  Place (Gated.families p.data.gates (PreparedLeaf.opened g u)) p.setup.base
    (p.prepared.board.plan.sheet.background u.2.1) sk T

variable (clear : Gated.Clear p.data.gates) (rs : RecShape p.data.R) (us : UpShape p.data.U)
    (pl : p.PlacedAt g u sk T)

include pl in
theorem placed_background :
    Background (Gated.families p.prepared.board.gates (PreparedLeaf.opened g u))
      (p.prepared.board.plan.sheet.background u.2.1) (p.prepared.layer g u) sk T :=
  fun addr deep _ gate ng => pl.2.2 addr deep gate ng

include pl clear rs us in
theorem placed_coupled :
    Coupled (machinePrograms SignerLog.sub) sk (p.prepared.installed a g u sk T)
      ((schema (p.prepared.layer g u)).service (Panel.suffix u.2.2)) (p.prepared.tree a q)
      Desk.labels (p.prepared.input a g u) (q-4) := by
  have gd := p.data.disjoint p.setup.base rs us (PreparedLeaf.opened g u)
  refine p.prepared.coupled a g u sk T clear gd pl.1 ?_ pl.2.1
    (p.placed_background g u sk T pl)
  intro addr deep form ng
  have miss : gateAt (Gated.families p.data.gates (PreparedLeaf.opened g u)) addr = none := by
    cases e : gateAt (Gated.families p.data.gates (PreparedLeaf.opened g u)) addr with
    | none => rfl
    | some s => exact False.elim ((gd addr s e).2 form)
  exact pl.2.2 addr deep miss ng

include pl clear in
theorem placed_padding :
    p.prepared.installed a g u sk T padding = p.prepared.board.desk.panel.back :=
  p.prepared.padding_eq a g u sk T clear (p.placed_background g u sk T pl)

variable {P B : Type} [Fintype P] (v : P → FourLeaf V) (game : P → Game Answer)
    (r : P → Starts) (H : P → DigTab) (keys : P → SecretKey) (I : P → Hash)

theorem placed_destination (lo : 4 ≤ q)
    (recOK : ∀ i, RecShape (v i).data.R) (upOK : ∀ i, UpShape (v i).data.U)
    (read : P → Tape 4 → Hash → B) :
    Matched lo (C := fun _ => PreparedLeaf.Completions (fun i => (v i).prepared) game r H keys I)
      (fun d c => read c.1 (firstFour lo d) c.2.val)
      (fun d c => read c.1 (firstFour lo d)
        ((v c.1).prepared.installed a (game c.1) (r c.1,H c.1,d) (keys c.1) c.2.val)) :=
  PreparedLeaf.match_of_gates (fun i => (v i).prepared) game r H keys I
    (fun i => (v i).data.disjoint (v i).setup.base (recOK i) (upOK i)
      (opening (config (game i)) (r i) (H i))) lo a read

end FourLeaf
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
