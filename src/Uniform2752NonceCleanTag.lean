import Uniform2752NonceCleanPair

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

open Uniform2752.Reader.ConcreteKernel (cleanTab_phiShift cleanTab_spliceMsg)
open Uniform2752.Reader.QuarterShift (phiShift)

theorem clean_spliced_shift (book : ∀ r, isQuarter r → ringQuery r ∈ D)
    (S : Loc → BitVec 256) (y : Tables D) (dummy : ↥msgCoordinates → BitVec 256) :
    cleanTab (spliceMsg (phiShift D book S y) dummy) = cleanTab y :=
  (cleanTab_spliceMsg _ _).trans (cleanTab_phiShift book S y)

structure TagRecord (D : Finset Query) where
  raw : RawTable
  spliced : Tables D
  coins : Coins
  selector : FibTab

def TagRecord.pair (b : TagRecord D) : Node × Node :=
  (normalized b.raw (extend D ∅ (cleanTab b.spliced))).getD (0,0)

def TagRecord.carry (b : TagRecord D) : Carry point2752 :=
  fun s _ _ _ _ => ⟨Top.markFor b.pair s.2.2.2.val, Top.token_lt _⟩

def TagRecord.key (b : TagRecord D) : PublicKey :=
  packetKey (extend D ∅ (cleanTab b.spliced)) b.pair

def tagLeaf (tags : B → TagRecord D) (desks : B → ReaderService.Desk images2752.sizes)
    (b : B) : ReaderLeaf :=
  ⟨(tags b).carry,(tags b).coins,(tags b).key,{desks b with selector := (tags b).selector}⟩

#print axioms clean_spliced_shift
#print axioms tagLeaf
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
