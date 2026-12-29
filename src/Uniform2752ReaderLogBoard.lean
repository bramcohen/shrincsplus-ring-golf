import Uniform2752ReaderLogRouted
import Uniform2752ReaderDeepRead
import Uniform2752ReaderRealized

/-! The concrete gate desk for a failure-log slot. Coupling, replay and
the charged output all use the same observed suffix and active tag. -/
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

structure PreparedLeaf where
  carry : Carry point2752
  coins : Coins
  board : Board SignerLog.sub.sizes

namespace PreparedLeaf
variable (p : PreparedLeaf)

def routed : RoutedLeaf :=
  ⟨⟨p.carry,p.coins,p.board.pk,p.board.desk⟩,p.board.route⟩

theorem proposal : p.routed.proposedBy = seedBid p.board.desk.quote := rfl

variable (a : ShrincsGolf.Adversary SignerLog.sub.sizes) (g : Game Answer)
    {q : ℕ} (u : ReaderAtom q)

abbrev opened := opening (config g) u.1 u.2.1

def layer := p.board.plan.layer u.2.1 (opened g u)

def tree (q : ℕ) := p.routed.active.tree (machinePrograms SignerLog.sub) a q

def freeSet := N0 p.board.base (N1 p.board.gates)

def installed (sk : SecretKey) (T : Hash) :=
  destS (schema (p.layer g u)) p.freeSet (p.tree a q) Desk.labels sk T (Panel.suffix u.2.2)

def input (i : ℕ) :=
  let Δ := p.layer g u
  let d := Panel.suffix u.2.2
  InputEvent Δ Desk.labels (p.tree a q) d
    (OtherEvent (Gated.families p.board.gates (opened g u)) Δ Desk.labels (p.tree a q) d) i

theorem coupled (sk : SecretKey) (T : Hash) (clear : Gated.Clear p.board.gates)
    (gd : GateDisj (Gated.families p.board.gates (opened g u)) p.board.base)
    (pr : Prescribed p.board.base T) (bf : BgForm (p.layer g u) sk T)
    (tw : TableWord p.board.gates T)
    (bk : Background (Gated.families p.board.gates (opened g u))
      (p.board.plan.sheet.background u.2.1) (p.layer g u) sk T) :
    Coupled (machinePrograms SignerLog.sub) sk (p.installed a g u sk T)
      ((schema (p.layer g u)).service (Panel.suffix u.2.2)) (p.tree a q)
      Desk.labels (p.input a g u) (q-4) := by
  have eq := Gated.coupled p.board.gates p.board.plan u.2.1 (opened g u) (p.tree a q)
    sk (Panel.suffix u.2.2) T (machinePrograms SignerLog.sub) clear gd pr bf tw bk
  dsimp only at eq
  rw [Gated.panel p.board.gates p.board.plan clear u.2.1 (opened g u)] at eq
  exact eq

theorem replay (clear : Gated.Clear p.board.gates) (i : Fin (q-4)) :
    p.routed.active.observedAt (machinePrograms SignerLog.sub) a g u i =
    Run ((schema (p.layer g u)).service (Panel.suffix u.2.2)) (p.tree a q) Desk.labels i.val := by
  change Run ((p.board.desk.panel.schemaAt u.2.1 (opened g u)).service (Panel.suffix u.2.2))
    (p.tree a q) Desk.labels i.val = _
  rw [p.board.decoded clear] <;> rfl

theorem marked (clear : Gated.Clear p.board.gates) (i : Fin (q-4)) {r : Query}
    {k : BitVec 256 → Raw SignerLog.sub.sizes Bool} {es : History SignerLog.sub.sizes}
    {rel : Empty × Coord → Bool}
    (read : Run ((schema (p.layer g u)).service (Panel.suffix u.2.2))
      (p.tree a q) Desk.labels i.val = ((Raw.ask r k,es),rel))
    (plain : ReaderService.Route.Plain r) (fresh : cached r es = none)
    (hit : (p.board.route.quote (es.map (annotate (opened g u))) r).bid.target
      (u.2.2 (Suffix.idx i))) :
    (p.routed.active.payment (machinePrograms SignerLog.sub) a g u
      p.routed.route p.routed.leaf.desk).event :=
  p.routed.active.paid_mark (machinePrograms SignerLog.sub) a g u p.routed.route
    p.routed.leaf.desk i ((p.replay a g u clear i).trans read) plain fresh hit

/-- At the very step flagged by a deep input witness the reader is
charging the row price. This statement is local, before averaging. -/
theorem input_price (clear : Gated.Clear p.board.gates)
    (gd : GateDisj (Gated.families p.board.gates (opened g u)) p.board.base)
    (i : Fin (q-4)) {r : Query} {k : BitVec 256 → Raw SignerLog.sub.sizes Bool}
    {es : History SignerLog.sub.sizes} {rel : Empty × Coord → Bool} {c : DCell} {v : Loc × Lab}
    (read : Run ((schema (p.layer g u)).service (Panel.suffix u.2.2))
      (p.tree a q) Desk.labels i.val = ((Raw.ask r k,es),rel))
    (fresh : cached r es = none)
    (found : deepAt (p.layer g u) r = some c) (hit : miss (p.layer g u) es c = some v) :
    (p.routed.active.offerAt (machinePrograms SignerLog.sub) a g u
      p.routed.proposedBy i).lowFee = SitePlan.deepPrice c.1 := by
  have plain := p.board.plan.plain_miss u.2.1 (opened g u) found hit
  have e := p.routed.active.quoted_at (machinePrograms SignerLog.sub) a g u
    p.routed.route p.routed.leaf.desk i ((p.replay a g u clear i).trans read) plain fresh
  refine (congrArg Bid.lowFee e).trans ?_
  have price := p.board.deep_fee u.2.1 (opened g u) gd (q := r) (c := c) found es
  change miss (p.board.plan.layer u.2.1 (opened g u)) es c = some v at hit
  rw [hit] at price
  exact price

end PreparedLeaf
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
