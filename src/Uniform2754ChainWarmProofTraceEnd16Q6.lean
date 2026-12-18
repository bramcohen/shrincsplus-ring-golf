import Uniform2754ChainWarmProofTraceChainTransfer
import Uniform2754ChainWarmProofTraceReady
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

namespace Forward.RoundedRates.Direct.Inverse.End16Q6
open Bulk.Capped (grid)
set_option maxRecDepth 48000
set_option maxHeartbeats 120000000
set_option exponentiation.threshold 65536
def w := emptied grid 16 6 1 883860568329288787424308
theorem guardsOk : (List.range 6).all (fun n => validPanel grid 16 6 n (w n)) = true := by decide +kernel
theorem paid (n : ℕ) (hn : n ≤ 6) :
    let S := Fast.run (quoteTable grid) 16 6 (2^192) (choose w) n
    (∀ s ∈ S.retained,S.fineWeight s ≤ weight (w n) s) ∧
    (∀ k ≤ 6,S.fallbackWeight k ≤ fallback grid 16 6 w n k) := by
  refine paidRows grid 16 6 w (emptyReady grid 16 6 1 883860568329288787424308) (by unfold Width;decide) (by decide) ?_ n hn
  intro i hi
  exact List.all_eq_true.mp guardsOk _ (List.mem_range.mpr hi)
#print axioms paid
def wild : List ℕ := [7039155928968922062966884171156179526,709213920397115132592731126185775211,17862403848185028931433967403433129,42025031152652575903015900585808,37107083101732605387922828969,14308300230072542597893705,2035798746333526162454]
theorem compareWild : (List.range 7).map (fallback grid 16 6 w 6) = wild := by decide +kernel
#print axioms compareWild
