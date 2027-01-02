import Uniform2752NonceCleanCells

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

theorem clean_normalized (raw : RawTable) (y : Tables D) :
    normalized raw (extend D ∅ (cleanTab y)) = normalized raw (extend D ∅ y) := by
  refine (Uniform2752.Reader.FocusedFoot.extra_scan_fixed (r := raw)
    (h := extend D ∅ (cleanTab y)) (g := extend D ∅ y)
    (fun q _ => congrFun (clean_mixed raw y) q) ?_).1
  intro q mem
  have k := TopReplay.treeList (TopReplay.scan raw (extend D ∅ (cleanTab y)))
    (extend D ∅ (cleanTab y)) (Top.scan_queries TopReplay.scanTags _) q mem
  exact clean_cell y q (.inr k.1)

theorem clean_packet (p : Node × Node) (y : Tables D) :
    packetKey (extend D ∅ (cleanTab y)) p = packetKey (extend D ∅ y) p := by
  refine (rootCells_packet_congr (h := extend D ∅ y)
    (g := extend D ∅ (cleanTab y)) (p := p) ?_).2
  intro q mem
  apply clean_cell y q
  right
  simp only [rootCells,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl | rfl | rfl
  · rw [classify_merge]; trivial
  · rw [(classify_repeat _).1]; trivial
  · rw [(classify_repeat _).2]; trivial

theorem clean_key (raw : RawTable) {x y : Tables D} (same : cleanTab x = cleanTab y) :
    let h := extend D ∅ (cleanTab x)
    let g := extend D ∅ y
    normalized raw h = normalized raw g ∧
    packetKey h ((normalized raw h).getD (0,0)) =
      packetKey g ((normalized raw g).getD (0,0)) := by
  dsimp only
  rw [same,clean_normalized]
  exact ⟨rfl,clean_packet _ y⟩

#print axioms clean_normalized
#print axioms clean_packet
#print axioms clean_key
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
