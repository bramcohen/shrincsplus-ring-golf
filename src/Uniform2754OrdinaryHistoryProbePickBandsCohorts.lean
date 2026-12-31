import Uniform2754OrdinaryHistoryProbePickBandsFinal
import Uniform2754OrdinaryHistorySlot
import Alias29PartialPhysical
import Alias29PartialStep
import Alias29ContactsPairCutRoot
import Alias29ContactsPairCut
import Uniform2754OrdinaryGapLimits
import Alias29ContactsPairSigns
import Uniform2754OrdinaryHistoryProbePickNetTable
import Uniform2754OrdinaryHistoryProbePickMarket
import Uniform2754OrdinaryHistoryProbeSwap
import Uniform2754OrdinaryHistoryEvidenceReplay
import Uniform2754OrdinaryReplayBill
import Uniform2754OrdinaryHistoryOmitWhole
import Uniform2754FinalOccurrence21
import Uniform2754OrdinaryHistoryDrawPrecise
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}
namespace Cohorts
variable {g : H → Status} {r : H → Run}
def live (g : H → Status) := univ.filter (fun j => (g j).live=true)
def released (w : ℕ) (g : H → Status) :=
 univ.filter fun j => ∃ i a m,g j = .released w i a m
def moved (b : ℕ) (g : H → Status) (r : H → Run) :=
 afterwards b g defer (Choice.plain ∘ r)
end Cohorts
end Seam.PhysicalSum.Bands
namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}
namespace Cohorts
variable {g : H → Status} {r : H → Run}
end Cohorts
end Seam.PhysicalSum.Bands
namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}
namespace Cohorts
variable {g : H → Status} {r : H → Run}
end Cohorts
end Seam.PhysicalSum.Bands
namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}
namespace Cohorts
variable {g : H → Status} {r : H → Run}
def layer (b age : ℕ) (g : H → Status) :=
 if age ≤ b then released (b-age) g else ∅
structure Counts where
 lit : ℕ
 one : ℕ
 two : ℕ
 three : ℕ
 deriving DecidableEq
def Counts.advance (s : Counts) (j total t : ℕ) : Counts :=
 ⟨j,s.lit+total-j,s.one,s.two-t⟩
end Cohorts
end Seam.PhysicalSum.Bands
namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}
namespace Cohorts
variable {g : H → Status} {r : H → Run}
end Cohorts
end Seam.PhysicalSum.Bands
namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}
namespace Cohorts
variable {g : H → Status} {r : H → Run}
end Cohorts
end Seam.PhysicalSum.Bands
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
