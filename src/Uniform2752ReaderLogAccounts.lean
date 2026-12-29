import Uniform2752ReaderAccounts
import Uniform2752ReaderLogInputs

/-! Count and price the same four-family failure-log walk. The
service-side charge depends on the observed tag, game and tape,
without needing to identify a particular secret pair. -/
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
variable {V : Type} (p : FourLeaf V)
    (a : ShrincsGolf.Adversary SignerLog.sub.sizes) (g : Game Answer)
    {q : ℕ} (u : ReaderAtom q)

def pay := p.prepared.routed.active.payment (machinePrograms SignerLog.sub) a g u
  p.prepared.routed.route p.prepared.routed.leaf.desk

def account (live : Prop) := (Account.ofWalk
  (p.prepared.routed.active.shortViews (machinePrograms SignerLog.sub) a g u)
  (p.bid a g u) (p.prepared.input a g u)).keep live

theorem nonnegative (live : Prop) : (p.account a g u live).Nonnegative :=
  Account.nn _ _ _ live

theorem budget (live : Prop) :
    (p.account a g u live).charge = if live then (p.pay a g u).fee else 0 :=
  Account.kept_charge live _

theorem counted (live : Prop) (cq : p.data.ChainQueries) (clear : Gated.Clear p.data.gates)
    (rs : RecShape p.data.R) (us : UpShape p.data.U) :
    let x := p.account a g u live
    ind (live ∧ ∃ i < q-4, p.prepared.input a g u i) ≤ x.D0 + x.M + x.A :=
  Account.input _ _ _ live (p.priced a g u cq clear rs us)

theorem seeds (clear : Gated.Clear p.data.gates) :
    (p.account a g u True).Jx =
      (J (Channel.states Desk.labels
        ((schema (p.prepared.layer g u)).service (Panel.suffix u.2.2))
        (p.prepared.tree a q) (q-4)) : ℚ) := by
  unfold account Account.keep
  rw [if_pos trivial]
  change (J (Channel.states Desk.labels
    ((p.prepared.board.desk.panel.schemaAt u.2.1 (PreparedLeaf.opened g u)).service
      (Panel.suffix u.2.2)) (p.prepared.tree a q) (q-4)) : ℚ) = _
  rw [p.prepared.board.decoded clear] <;> rfl

end FourLeaf
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
