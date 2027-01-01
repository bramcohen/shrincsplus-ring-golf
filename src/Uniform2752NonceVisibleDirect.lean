import Uniform2752NonceVisibleRun
import Uniform2752NonceDirectCache

/-! NonceVisibleDesk2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open CappedWriter (size programs)
open Channel Channel.Live Uniform2752.Reader.PM
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open _root_.Uniform2752.Reader.Prep (Tags)
open _root_.Alias29.U2754.Images
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
attribute [local irreducible] Bank.book

open _root_.Alias29.U2752 (legacy2752)
namespace SignedRow
variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    [MemberTab (Member F T a D R) D]

    (d : DirectData (Member F T a D R)) (hb : Bank.book ⊆ D) (Q : ℕ)
open Short2755.Primary.RootGame.Alias29.External (Game config)
open Short2755.Primary.RootGame.Alias29.External.Projection (Starts DigTab opening FibTab)
open ReaderService ReaderService.VisibleDesk

variable {B : Type}

structure PaidCopy (M B : Type) (n : ℕ) where
  member : M
  suffix : Tp n
  tag : B
  head : Starts × DigTab
  game : Game _root_.Alias29.Digest.Answer

variable (x : PaidCopy (Member F T a D R) B (Q - 6))

def paidCopy : VisibleDesk.Copy size B (Q - 6) :=
  let r := prepare (compiled (directRows d hb) Q) x.member
  { tag := x.tag
    tree := r.tree
    ordinary := schema (r.menu.layer r.seed (ordinaryHash x.member))
    tape := x.suffix
    digest := x.head.2
    lookup := opening (config x.game) x.head.1 x.head.2 }

theorem paidCopy_lookup :
    (paidCopy d hb Q x).lookup = opening (config x.game) x.head.1 x.head.2 := rfl

theorem ordinaryReply (es : History size) (m : Message) :
    let r := compiled (directRows d hb) Q x.member
    let h := ordinaryHash x.member
    let o := opening (config r.signing.game) (starts r.signing.salt) (r.signing.digest r.menu h)
    (paidCopy d hb Q x).payload es m =
      (o m).bind (fun k => (d.catalog x.member k).bind (fun row => row.pack k)) := rfl

theorem ordinaryWord (es : History size) (q : Query) :
    let r := prepare (compiled (directRows d hb) Q) x.member
    (paidCopy d hb Q x).answer es q =
      (rule (r.menu.layer r.seed (ordinaryHash x.member)) es q emptyView).getD
        (tapeAt x.suffix es) := rfl

#print axioms paidCopy_lookup
#print axioms ordinaryReply
#print axioms ordinaryWord
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
