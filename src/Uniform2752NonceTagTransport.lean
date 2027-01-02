import Uniform2752NonceCleanTag

/-! TagCleanOpening2752. -/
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

variable {I : Type} (xs : I → PaidCopy (Member F T a D R) B (Q - 6))
    (fib : B → FibTab)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log (TagLeafProjection)

open _root_.Alias29.U2752 (images2752)
open _root_.Alias29.U2752.SignerLog.CapIssue (packetKey)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open _root_.Alias29.U2754.DigestP (Carry)
open ReaderService.MarkCapacity

open _root_.Alias29.Contest (extend)
open _root_.Alias29.U2752
open _root_.Alias29.U2752.PacketClassifier (classifyQuery classify_merge classify_repeat)
open _root_.Alias29.Images.FieldTree (Node)
open Uniform2752.Reader.PlaceLayers (cls)
open Uniform2752.Reader.ConcreteKernel (cleanTab spliceMsg msgCoordinates)
open TopReplay (normalized mixed keptScan)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ringQuery ring_low)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical (isQuarter)
attribute [local irreducible] classifyQuery

variable (tags : B → TagRecord D) (desks : B → ReaderService.Desk images2752.sizes)

def MemberAlignment : Prop :=
  ∀ i, let x := xs i
       let t := x.member
       let b := tags x.tag
       b.raw = t.val.2.1.1 ∧
        cleanTab b.spliced = cleanTab (MemberTab.tab t) ∧
        b.coins = coinAt T a D R t.val

def ObservedRow : Prop :=
  ∀ i, let x := xs i
       let r := d.row x.member
       r.signing.game = x.game ∧ starts r.signing.salt = x.head.1

theorem member_key (aligned : MemberAlignment Q xs tags) (i : I) :
    let x := xs i
    let t := x.member
    let b := tags x.tag
    b.pair = (memberScan t).getD (0,0) ∧
      b.key = packetKey (ordinaryHash t) (directRows d hb t).signing.pair := by
  intro x t b
  obtain ⟨raw,same,_⟩ := aligned i
  have result := clean_key t.val.2.1.1 same
  change b.raw = t.val.2.1.1 at raw
  change (normalized b.raw (extend D ∅ (cleanTab b.spliced))).getD (0,0) =
    (memberScan t).getD (0,0) ∧
    packetKey (extend D ∅ (cleanTab b.spliced))
      ((normalized b.raw (extend D ∅ (cleanTab b.spliced))).getD (0,0)) =
        packetKey (ordinaryHash t) ((memberScan t).getD (0,0))
  rw [raw]
  exact ⟨congrArg (fun p : Option (Node × Node) => p.getD (0,0)) result.1,result.2⟩

theorem tag_tree (aligned : MemberAlignment Q xs tags) (i : I) :
    (paidCopy d hb Q (xs i)).tree =
      (tagLeaf tags desks (xs i).tag).physical.tree programs a (Q - 2) := by
  let t := (xs i).member
  change treeAt a Q (coinAt T a D R t.val)
      (packetKey (ordinaryHash t) (directRows d hb t).signing.pair) =
    treeAt a Q (tags (xs i).tag).coins (tags (xs i).tag).key
  rw [(aligned i).2.2, (member_key d hb Q xs tags aligned i).2]

theorem tag_transport (aligned : MemberAlignment Q xs tags) (obs : ObservedRow d Q xs) :
    Transported d hb Q xs (tagLeaf tags desks) := by
  intro i
  exact ⟨(aligned i).2.2,(member_key d hb Q xs tags aligned i).2,obs i⟩

theorem tag_opening (aligned : MemberAlignment Q xs tags) (obs : ObservedRow d Q xs) :
    VisibleOpening d hb Q xs (tagLeaf tags desks) :=
  visible_opening d hb Q xs _ (tag_transport d hb Q xs tags desks aligned obs)

#print axioms member_key
#print axioms tag_tree
#print axioms tag_transport
#print axioms tag_opening
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
