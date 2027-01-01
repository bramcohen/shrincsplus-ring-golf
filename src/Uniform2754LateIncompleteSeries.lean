import Uniform2754LateProductEndRoot
import Uniform2754LateProductSeries

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
open Finset PooledRows Ordered.Census
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.SheetMass
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 20000

open Reentry.Paired.Forest.Single.Prefix.Mixed.Ending.PacketCounts
open _root_.Uniform2754.LateProduct
open Reentry.Paired.Forest.Single.Prefix.Mixed.Ending

theorem weightedIncomplete_of_series
    (series : ∀ n u c, Width u → 7 ≤ n → n ≤ 28 → c < 2 →
      ∃ C : Witness, terminalCheck C n u c = true ∧ SeriesChecks C n u c) :
    pooled incomplete ≤ (384789314 : ℚ) := by
  let W : ℕ → ℕ → ℕ → Witness := fun n u c =>
    if h : Width u ∧ 7 ≤ n ∧ n ≤ 28 ∧ c < 2 then
      Classical.choose (series n u c h.1 h.2.1 h.2.2.1 h.2.2.2)
    else fun _ _ => 0
  have hW : ∀ n u c (hu : Width u) (lo : 7 ≤ n) (hn : n ≤ 28) (hc : c < 2),
      terminalCheck (W n u c) n u c = true ∧ SeriesChecks (W n u c) n u c := by
    intro n u c hu lo hn hc
    have h : Width u ∧ 7 ≤ n ∧ n ≤ 28 ∧ c < 2 := ⟨hu, lo, hn, hc⟩
    simpa only [W, dif_pos h] using Classical.choose_spec (series n u c hu lo hn hc)
  refine weightedIncomplete_of_root (root_of_last W
    (fun n u c hu lo hn hc => (hW n u c hu lo hn hc).1)
    (fun n u c hu lo hn hc => (hW n u c hu lo hn hc).2.terminal_setup) ?_)
  intro n u c hu lo hn hc hs last
  have start := @series_start (W n u c) n u c (normalizer u n)
    (finalPage n u c (PacketCounts.tariff n u c)) hu hn lo hc hs (hW n u c hu lo hn hc).2
  unfold stepCost at start
  unfold LastRows at last
  exact start last

#print axioms weightedIncomplete_of_series
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
