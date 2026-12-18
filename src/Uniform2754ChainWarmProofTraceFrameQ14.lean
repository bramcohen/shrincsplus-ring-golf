import Uniform2754ChainWarmProofTraceFrame
import Uniform2754ChainWarmProofTraceStream16Q14
import Uniform2754ChainWarmProofTraceStream32Q14
import Uniform2754ChainWarmProofTraceStream64Q14
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 340000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)

open PhysicalSum.ChainRim.Temperature (Current)

namespace Forward

namespace RoundedRates

namespace Direct

namespace Inverse

open WarmCore.Intake (Occupancy)
open WarmCore.Intake
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 65536

open Bulk.Capped (grid validated)
open Light.Stream (Saved)
open LeanBridge (binding)

namespace WarmLoad14
open WarmCore.Intake.Light.Stream

def frame16 : Frame 16 14 :=
  pack 16 14 1 1076235633916505472714514 (by unfold Width;decide) (by decide)
    Stream16Q14.w6 Stream16Q14.d6 Stream16Q14.wild Stream16Q14.h6 (by
      rw [Stream16Q14.h6.costs]
      exact Stream16Q14.lost)

#print axioms frame16

def frame32 : Frame 32 14 :=
  pack 32 14 1 1973034496424497208821206 (by unfold Width;decide) (by decide)
    Stream32Q14.w6 Stream32Q14.d6 Stream32Q14.wild Stream32Q14.h6 (by
      rw [Stream32Q14.h6.costs]
      exact Stream32Q14.lost)

#print axioms frame32

def frame64 : Frame 64 14 :=
  pack 64 14 1 62889912767650867644102414 (by unfold Width;decide) (by decide)
    Stream64Q14.w6 Stream64Q14.d6 Stream64Q14.wild Stream64Q14.h6 (by
      rw [Stream64Q14.h6.costs]
      exact Stream64Q14.lost)

#print axioms frame64

def book : Frames 13 := triple 13 frame16 frame32 frame64

theorem payable (fee : Row → ℚ)
    (fine : ∀ s ∈ Frames.live book, Frames.rates 13 (.inl s) ≤ fee (.inl s))
    (wild : ∀ k ≤ 14, Frames.rates 13 (.inr k) ≤ fee (.inr k))
    (x : ℚ) (hx : (Frames.table book fee).amount 13 (2^192) ≤ x) :
    Tight.Witness (2^500) 13 x :=
  Frames.finish book (by decide) fee fine wild x hx

#print axioms payable
