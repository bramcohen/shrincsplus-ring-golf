import ReaderIssuedUndoMask2752
import ReaderSnapshotFrameOutcome2752
import Uniform2752NonceCleanPair

/-! ReaderUndoDecoder2752. -/
namespace Uniform2752.Reader.ConcreteKernel.InstalledPosterior
open ShrincsGolf
open _root_.Alias29.U2752 (SignerLog legacy2752 Top)
open _root_.Alias29.Contest (extend)
open _root_.Alias29.Images.FieldTree (Node)
open _root_.Alias29.U2754.Images (RawTable)
open _root_.Alias29.U2754.DigestP (Carry)
open _root_.Uniform2752.Reader.PM (quarter_book)
open _root_.Uniform2752.Reader.QuarterShift (phiShiftEquiv)
open _root_.Uniform2752.Reader.PaidCylinder (paidBase)
open _root_.Uniform2752.Reuse.Mask.LogRows (decisions)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (domain bank messages)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed (msg_low)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay
  (normalized mixed keptScan)
open _root_.Uniform2752.Reader.FocusedFoot (extra_scan_fixed)
open _root_.Uniform2752.Reader.PlaceLayers (layerLeaves)
open _root_.Uniform2752.Reader.Program (queryList)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open Short2755.Primary.RootGame.Alias29.External.Strong2754.Physical (decoderP)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge (quietScan)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open DirectColumn (SeedWords SaltWords)
open Short2755.Primary.RootGame.Counter92 (Salt)
open Short2755.Primary.RootGame.Alias29.External.Projection (FibTab msg)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (usable)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 10000

open Uniform2752.Reader.PM.UpperWalk (undo)
open Uniform2752.Reader.Prep.Measure.Snapshot (FrameDigest)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
  (Signing SignedRow Menu)
open Short2755.Primary.RootGame.Alias29.External.Projection (screened)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
  (Tables)

variable (a : Adversary SignerLog.sub.sizes) (Q : ℕ) (input : Input legacy2752.sizes .sign)

def inverseTable (raw : RawTable) (h : Tables (domain a Q)) : Tables (domain a Q) :=
  (undo raw (extend (domain a Q) ∅ h) (domain a Q)).posteriorOrdinary

def inverseLive (raw : RawTable) (h : Tables (domain a Q)) :=
  frameLive a Q input (inverseTable a Q raw h)

def inverseDecoder (raw : RawTable) (h : Tables (domain a Q)) (s : SeedWords) :=
  decoderP point2752 (quietScan (carryOfTop raw h))
    (rowDecisions a Q input (inverseTable a Q raw h) s)

def inverseKernel : RawTable → Tables (domain a Q) → Payload → ℚ :=
  posteriorKernel (inverseLive a Q input) (inverseDecoder a Q input) (fun _ h => observedWords a Q h)

def inverseDecoded : DecodedKernel (inverseKernel a Q input) :=
  posteriorDecodedKernel _ _ _

theorem inverseFlat : Marginal.Flat (inverseKernel a Q input) :=
  posteriorKernel_flat _ _ _

theorem inverse_seed_count (raw : RawTable) (h : Tables (domain a Q)) (s : SeedWords) :
    (Fintype.card {i : Fin (inverseDecoded a Q input).N //
      ((inverseDecoded a Q input).dec raw h i).1 = s} : ℚ) =
    ((inverseDecoded a Q input).N : ℚ) / Fintype.card SeedWords :=
  Marginal.seed_fibre_mass (inverseDecoded a Q input) (inverseFlat a Q input) raw h s

theorem inverseDecoded_positive (raw : RawTable) (h : Tables (domain a Q))
    (i : Fin (inverseDecoded a Q input).N) :
    0 < inverseKernel a Q input raw h ((inverseDecoded a Q input).dec raw h i) := by
  let dk := inverseDecoded a Q input
  let x := dk.dec raw h i
  letI : Nonempty {j : Fin dk.N // dk.dec raw h j = x} := ⟨⟨i, rfl⟩⟩
  have card : (0 : ℚ) < Fintype.card {j : Fin dk.N // dk.dec raw h j = x} := by positivity
  rw [dk.count] at card
  change 0 < inverseKernel a Q input raw h x
  by_contra! nonpos
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg dk.N) nonpos)) card

theorem inverseDecoded_live_frames (raw : RawTable) (h : Tables (domain a Q))
    (i : Fin (inverseDecoded a Q input).N)
    (on : inverseLive a Q input raw h ((inverseDecoded a Q input).dec raw h i).1 = true) :
    let x := (inverseDecoded a Q input).dec raw h i
    ∃ fib, x.2.2.2.2 = some fib ∧ ∀ k : Salt × Message,
      fib (k, inverseDecoder a Q input raw h x.1 (observedWords a Q h k)) = observedWords a Q h k :=
  posteriorProductWt_live (inverseLive a Q input raw h) (inverseDecoder a Q input raw h)
    (observedWords a Q h) _ on (inverseDecoded_positive a Q input raw h i)

theorem inverseDecoded_inactive_frame (raw : RawTable) (h : Tables (domain a Q))
    (i : Fin (inverseDecoded a Q input).N)
    (off : inverseLive a Q input raw h ((inverseDecoded a Q input).dec raw h i).1 = false) :
    ((inverseDecoded a Q input).dec raw h i).2.2.2.2 = none :=
  posteriorProductWt_inactive (inverseLive a Q input raw h) (inverseDecoder a Q input raw h)
    (observedWords a Q h) _ off (inverseDecoded_positive a Q input raw h i)

#print axioms inverseFlat
#print axioms inverse_seed_count
#print axioms inverseDecoded_positive
#print axioms inverseDecoded_live_frames
#print axioms inverseDecoded_inactive_frame

end
end Uniform2752.Reader.ConcreteKernel.InstalledPosterior
