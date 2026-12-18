import Uniform2754ChainWarmProofTraceLagHornerAnyQ9Profile0
import Uniform2754ChainWarmProofTraceLagHornerAnyQ9Profile1
import Uniform2754ChainWarmProofTraceLagHornerAnyQ9Profile2
import Uniform2754ChainWarmProofTraceLagHornerAnyQ9Profile3
import Uniform2754ChainWarmProofTraceLagHornerAnyQ9Profile4
import Uniform2754ChainWarmProofTraceLagHornerAnyQ9Profile5
import Uniform2754ChainWarmProofTraceLagHornerAnyQ9Quotes0
import Uniform2754ChainWarmProofTraceLagHornerAnyQ9Quotes1
import Uniform2754ChainWarmProofTraceLagHornerAnyQ9Quotes2
import Uniform2754ChainWarmProofTraceLagHornerAnyQ9Quotes3
import Uniform2754ChainWarmProofTraceLagHornerAnyQ9Quotes4
import Uniform2754ChainWarmProofTraceLagHornerAnyQ9Quotes5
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


namespace Forward.RoundedRates.Direct.Inverse.Frames.AnyLoad.Small.L9
open PhysicalSum.ChainRim.PackedRow.MenuDP.BatchMenu.Scalar.Direct.General
set_option maxHeartbeats 250000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 100000

open EightMenu (key ordered owner8 owned)
open WarmCore.Intake.Light
theorem pricesOk : menu.checked := by
  intro f hf hf' g hg
  interval_cases f <;> interval_cases g
  · exact safe1by0
  · exact safe1by1
  · exact safe1by2
  · exact safe1by3
  · exact safe1by4
  · exact safe1by5
  · exact safe2by0
  · exact safe2by1
  · exact safe2by2
  · exact safe2by3
  · exact safe2by4
  · exact safe2by5
  · exact safe3by0
  · exact safe3by1
  · exact safe3by2
  · exact safe3by3
  · exact safe3by4
  · exact safe3by5
  · exact safe4by0
  · exact safe4by1
  · exact safe4by2
  · exact safe4by3
  · exact safe4by4
  · exact safe4by5
  · exact safe5by0
  · exact safe5by1
  · exact safe5by2
  · exact safe5by3
  · exact safe5by4
  · exact safe5by5
  · exact safe6by0
  · exact safe6by1
  · exact safe6by2
  · exact safe6by3
  · exact safe6by4
  · exact safe6by5

theorem frontMenu (d : Fin 4) (m : Mask) (h : m ∈ Bands.first d) : menu.Front d m := by
  rw [←maskSlot_ok m] at h ⊢
  obtain ⟨e, rfl⟩ := EightMenu.ordered (maskSlot m) d h
  generalize maskSlot m = x at *
  fin_cases x
  · exact (e rfl).elim
  · exact passF1
  · exact passF2
  · exact passF3
  · exact passF4
  · exact passF5
  · exact passF6
  · exact passF7
  · exact passF8
  · exact passF9
  · exact passF10
  · exact passF11
  · exact passF12
  · exact passF13
  · exact passF14
  · exact passF15

theorem baseBack : ∀ x : Fin 16, menu.Back 0 (masked x) := by
  intro x
  fin_cases x
  · exact passG0L0
  · exact passG1L0
  · exact passG2L0
  · exact passG3L0
  · exact passG4L0
  · exact passG5L0
  · exact passG6L0
  · exact passG7L0
  · exact passG8L0
  · exact passG9L0
  · exact passG10L0
  · exact passG11L0
  · exact passG12L0
  · exact passG13L0
  · exact passG14L0
  · exact passG15L0

theorem lateMenu (v : Mask) (c : ℕ) (hc : c ≤ 9) : menu.Back (lateClass v (Send.Sleep.capAt 9 c)) v := by
  by_cases h : isolated v
  · rw [lateClass,if_pos h]
    obtain ⟨i,hi,rfl⟩ := h
    generalize hn : min 11 (Send.Sleep.capAt 9 c) = n
    have z : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 9 := by
      unfold Send.Sleep.capAt blockLimit at hn
      split_ifs at hn <;> omega
    have h' : i=2 ∨ i=3 := by omega
    rcases h' with rfl|rfl
    · rw [←show masked 4 = ({2} : Mask) by decide +kernel]
      rcases z with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact passG4L0
      · exact passG4L1
      · exact passG4L2
      · exact passG4L3
      · exact passG4L4
      · exact passG4L5
      · exact passG4L9
    · rw [←show masked 8 = ({3} : Mask) by decide +kernel]
      rcases z with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact passG8L0
      · exact passG8L1
      · exact passG8L2
      · exact passG8L3
      · exact passG8L4
      · exact passG8L5
      · exact passG8L9
  rw [lateClass,if_neg h,←maskSlot_ok v]
  exact baseBack _

theorem menuOk : menu.good := ⟨frontMenu,lateMenu⟩
#print axioms menuOk
#print axioms pricesOk
