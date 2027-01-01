import ReaderPosteriorCount2752
import ReaderPosteriorPaid2752
import ReaderPosteriorWeights2752
import SignLogInstalledGridPhysical2752
import Uniform2752ReaderPanels

/-! The normalized posterior kernel and selector at a given carry reader.
See ReaderPosteriorStatements2752. -/
namespace Uniform2752.Reader.ConcreteKernel
open Finset ShrincsGolf
open _root_.Alias29.U2752 (legacy2752 SignerLog)
open _root_.Alias29.U2754.DigestP (Carry)
open _root_.Alias29.U2754.Images (RawTable Bank)
open Short2755.Primary.RootGame.Counter92 (Salt)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (usable)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open Short2755.Primary.RootGame.Alias29.External.Projection (FibTab msg)
open Short2755.Primary.RootGame.Alias29.External.Strong2754.Physical (decoderP)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge (quietScan)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Uniform2752.Reader.ForwardLeaves (forwardLeaves tagInputs2752)
open Uniform2752.Reader.KernelMatch (oldEligible rowBase)
open Uniform2752.Reader.PaidCylinder (paidBase)
open Uniform2752.Reader.Prep (Draw)
open Uniform2752.Reader.QuarterShift (phiShift phiShiftEquiv)
open Uniform2752.Reuse.Mask.LogRows (decisions failure Ut₀ Us₀ Ub₀ Uo₀)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ringQuery)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical (isQuarter)
open Uniform2754.Menu.Transport.QueueSite (Loc)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 240000
set_option exponentiation.threshold 10000

abbrev PosteriorSeed := Loc → BitVec 256
abbrev PosteriorValue := PosteriorSeed × (Message → BitVec 256) × SecretKey ×
  (↥msgCoordinates → BitVec 256) × Option FibTab

variable {D : Finset Query}

def posteriorScan (readCarry : RawTable → Tables D → Carry point2752)
    (raw : RawTable) (h : Tables D) :=
  quietScan (readCarry raw (cleanTab h))

theorem posteriorScan_phiShift
    (readCarry : RawTable → Tables D → Carry point2752)
    (book : ∀ r, isQuarter r → ringQuery r ∈ D)
    (raw : RawTable) (seed : PosteriorSeed) (h : Tables D) :
    posteriorScan readCarry raw (phiShift D book seed h) =
      posteriorScan readCarry raw h := by
  simp only [posteriorScan, cleanTab_phiShift]

theorem posteriorScan_spliceMsg
    (readCarry : RawTable → Tables D → Carry point2752)
    (raw : RawTable) (h : Tables D) (dummy : ↥msgCoordinates → BitVec 256) :
    posteriorScan readCarry raw (spliceMsg h dummy) = posteriorScan readCarry raw h := by
  simp only [posteriorScan, cleanTab_spliceMsg]

variable (hb : Bank.book ⊆ D) (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (readCarry : RawTable → Tables D → Carry point2752)
    (book : ∀ r, isQuarter r → ringQuery r ∈ D)
    (present : ∀ rm : Salt × Message, msg rm.1 rm.2 ∈ D)

def posteriorGood (h : Tables D) : Bool :=
  decide (usable (decisions hb (paidBase hb input) h))

def posteriorDecoderAt (raw : RawTable) (h : Tables D) :=
  decoderP point2752 (posteriorScan readCarry raw h) (decisions hb (paidBase hb input) h)

def posteriorKernel (raw : RawTable) (h : Tables D) (x : PosteriorValue) : ℚ :=
  posteriorProductWt (fun seed => posteriorGood hb input (phiShift D book seed h))
    (fun seed => posteriorDecoderAt hb input readCarry raw (phiShift D book seed h))
    (msgWords present h) x

theorem posteriorKernel_nonneg (raw : RawTable) (h : Tables D) (x : PosteriorValue) :
    0 ≤ posteriorKernel hb input readCarry book present raw h x :=
  posteriorProductWt_nonneg _ _ _ _

theorem posteriorKernel_sum_one (raw : RawTable) (h : Tables D) :
    (∑ x : PosteriorValue, posteriorKernel hb input readCarry book present raw h x) = 1 :=
  posteriorProductWt_sum_one _ _ _

theorem posteriorKernel_seed_salt_mass (raw : RawTable) (h : Tables D)
    (seed : PosteriorSeed) (salt : Message → BitVec 256) :
    (∑ x : SecretKey × (↥msgCoordinates → BitVec 256) × Option FibTab,
      posteriorKernel hb input readCarry book present raw h (seed, salt, x)) =
      ((Fintype.card PosteriorSeed : ℚ) * (Fintype.card (Message → BitVec 256) : ℚ))⁻¹ :=
  posteriorProductWt_seed_salt_mass _ _ _ seed salt

def posteriorDecoded : DecodedKernel (posteriorKernel hb input readCarry book present) :=
  mkDecodedKernel _ (posteriorKernel_nonneg hb input readCarry book present)
    (posteriorKernel_sum_one hb input readCarry book present)

theorem posteriorDecoded_seed_count (raw : RawTable) (h : Tables D) (seed : PosteriorSeed) :
    let dk := posteriorDecoded hb input readCarry book present
    (Fintype.card {s : Fin dk.N // (dk.dec raw h s).1 = seed} : ℚ) =
      (dk.N : ℚ) / Fintype.card PosteriorSeed :=
  (posteriorDecoded hb input readCarry book present).seed_count_of_seed_salt_mass
    (posteriorKernel_seed_salt_mass hb input readCarry book present) raw h seed

def posteriorSelector (a : Adversary SignerLog.sub.sizes)
    (l : (forwardLeaves D hb (paidBase hb input)).2.2.LiveLeaf
      (fun k => usable (failure hb (paidBase hb input) k))) : Draw :=
  let key := (forwardLeaves D hb (paidBase hb input)).2.2.key l.val
  prodDraw (Draw.support (coinSample a).law)
    (sfDraw (decoderP point2752 (posteriorScan readCarry key.1 key.2.2)
      (failure hb (paidBase hb input) key)))

def posteriorTags (a : Adversary SignerLog.sub.sizes) :=
  (tagInputs2752 D (fun _ _ => Ut₀ hb (paidBase hb input))
    (fun _ _ => Us₀ hb (paidBase hb input)) (fun _ _ => Ub₀ hb (paidBase hb input))
    (fun _ _ => Uo₀ hb (paidBase hb input)) hb (paidBase hb input)
    (posteriorSelector hb input readCarry a)).T

theorem posterior_same_base_count (a : Adversary SignerLog.sub.sizes)
    (b : PosteriorBase a) (l : Bool) :
    let dk := posteriorDecoded hb input readCarry book present
    let T := posteriorTags hb input readCarry a
    Fintype.card {e : Rows T a D (Fin dk.N) //
      rowBase T a D (Fin dk.N) e = b ∧
        oldEligible (failure hb (paidBase hb input)) T a D (Fin dk.N) e = l} =
    Fintype.card {e : Rows T a D (Fin dk.N) //
      rowBase T a D (Fin dk.N) e = b ∧
        posteriorGood hb input
          (phiShift D book (dk.dec e.2.1.1 e.2.2.1 e.2.2.2.2).1 e.2.2.1) = l} :=
  forward_decoded_same D hb (paidBase hb input) (posteriorSelector hb input readCarry a) a
    (posteriorDecoded hb input readCarry book present) Prod.fst (phiShiftEquiv D book)
    (posteriorDecoded_seed_count hb input readCarry book present) b l

#print axioms posteriorScan_phiShift
#print axioms posteriorScan_spliceMsg
#print axioms posteriorKernel_nonneg
#print axioms posteriorKernel_sum_one
#print axioms posteriorKernel_seed_salt_mass
#print axioms posteriorDecoded_seed_count
#print axioms posterior_same_base_count
end
end Uniform2752.Reader.ConcreteKernel
