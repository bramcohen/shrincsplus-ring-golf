import Uniform2754ChainWarmProofTraceLagHornerMenuQ8Ready
import Uniform2754ChainWarmProofTraceLagHornerMenuQ8Cash1
import Uniform2754ChainWarmProofTraceLagHornerMenuQ8Cash2
import Uniform2754ChainWarmProofTraceLagHornerMenuQ8Cash3
import Uniform2754ChainWarmProofTraceLagHornerMenuQ8Cash4
import Uniform2754ChainWarmProofTraceLagHornerMenuQ8Cash5
import Uniform2754ChainWarmProofTraceLagHornerMenuQ8Cash6
import Uniform2754ChainWarmProofTraceLagHornerMenuQ8Cash7
import Uniform2754ChainWarmProofTraceLagHornerMenuQ8Cash8
import Uniform2754ChainWarmProofTraceLagHornerMenuQ8Cash9
import Uniform2754ChainWarmProofTraceLagHornerMenuQ8Cash10
import Uniform2754ChainWarmProofTraceLagHornerMenuQ8Cash11
import Uniform2754ChainWarmProofTraceLagHornerMenuQ8Cash12
import Uniform2754ChainWarmProofTraceLagHornerMenuQ8Cash13
import Uniform2754ChainWarmProofTraceLagHornerMenuQ8Cash14
import Uniform2754ChainWarmProofTraceLagHornerMenuQ8Cash15
import Uniform2754ChainWarmProofTraceLagHornerMenuQ8Total
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)
open PhysicalSum.ChainRim.Temperature (jointValid Current)

set_option maxHeartbeats 2000000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536
open Wide.History2754.Draws


namespace EightMenu
open PhysicalSum.ChainRim.PackedRow.MenuDP.BatchMenu.Scalar.Direct.General
set_option maxHeartbeats 250000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 100000

open Forward.RoundedRates.Direct.Inverse
open Forward.RoundedRates.Direct.Inverse.Frames
open WarmCore.Intake.Light.Lag.Horner.WideCohort8
set_option maxHeartbeats 450000000
def values8 (d : Fin 4) :=
  ∑ k ∈ Finset.range 9, ∑ m ∈ (Finset.range 16).filter (owned d.val), frozen m k

theorem selectedCash (d : Fin 4) (m k : ℕ) (hm : m ∈ (Finset.range 16).filter (owned d.val))
    (hk : k < 9) : compute8 d k m ≤ frozen m k := by
  obtain ⟨lt,pos⟩ := mem_filter.mp hm
  rw [mem_range] at lt
  have h : 1 ≤ m := pos.1
  have chosen : ∀ x : Fin 16,∀ a : Fin 4,owned a.val x.val → a = selector x.val := by
    decide +kernel
  have he : d = selector m := chosen ⟨m,lt⟩ d pos
  rw [he]
  apply le_trans (priceVia m k)
  apply le_of_eq
  interval_cases m
  · exact cash1 k hk
  · exact cash2 k hk
  · exact cash3 k hk
  · exact cash4 k hk
  · exact cash5 k hk
  · exact cash6 k hk
  · exact cash7 k hk
  · exact cash8 k hk
  · exact cash9 k hk
  · exact cash10 k hk
  · exact cash11 k hk
  · exact cash12 k hk
  · exact cash13 k hk
  · exact cash14 k hk
  · exact cash15 k hk

theorem exactTotals (d : Fin 4) : complete8 d ≤ values8 d := by
  unfold complete8
  calc
    _ ≤ ∑ k ∈ Finset.range 9,∑ m ∈ (Finset.range 16).filter (owned d.val),frozen m k := by
        apply sum_le_sum
        intro k hk
        apply sum_le_sum
        intro m hm
        exact selectedCash d m k hm (mem_range.mp hk)
    _ = _ := rfl

theorem loadEight : Tight.Witness (2^500) 7 (380841687/10^9) :=
  loadEightVia groupsReady menusReady bandsReady values8 _ exactTotals (by decide +kernel)

#print axioms loadEight
