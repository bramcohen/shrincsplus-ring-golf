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

namespace Forward.RoundedRates.Direct.Inverse.End32Q7
open Bulk.Capped (grid)
set_option maxRecDepth 48000
set_option maxHeartbeats 120000000
set_option exponentiation.threshold 65536
def w := emptied grid 32 7 1 2221334299415852079228124
theorem guardsOk : (List.range 6).all (fun n => validPanel grid 32 7 n (w n)) = true := by decide +kernel
theorem paid (n : ℕ) (hn : n ≤ 6) :
    let S := Fast.run (quoteTable grid) 32 7 (2^192) (choose w) n
    (∀ s ∈ S.retained,S.fineWeight s ≤ weight (w n) s) ∧
    (∀ k ≤ 7,S.fallbackWeight k ≤ fallback grid 32 7 w n k) := by
  refine paidRows grid 32 7 w (emptyReady grid 32 7 1 2221334299415852079228124) (by unfold Width;decide) (by decide) ?_ n hn
  intro i hi
  exact List.all_eq_true.mp guardsOk _ (List.mem_range.mpr hi)
#print axioms paid
def wild : List ℕ := [3045413282457584521496781379979627840,319117697604097381182762964409825992,8278470601183254754403874104834649,23803031990810932091156157191711,27646916083652263631696214034,15828907544676980226916929,4466808133023434327761,498144886353803168]
theorem compareWild : (List.range 8).map (fallback grid 32 7 w 6) = wild := by decide +kernel
#print axioms compareWild
