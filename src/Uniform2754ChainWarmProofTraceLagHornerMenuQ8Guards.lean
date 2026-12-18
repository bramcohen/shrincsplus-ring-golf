import Uniform2754ChainWarmProofTraceLagHornerMenuQ8F1
import Uniform2754ChainWarmProofTraceLagHornerMenuQ8F2
import Uniform2754ChainWarmProofTraceLagHornerMenuQ8G4L0
import Uniform2754ChainWarmProofTraceLagHornerMenuQ8G1L0
import Uniform2754ChainWarmProofTraceLagHornerMenuQ8Batch0
import Uniform2754ChainWarmProofTraceLagHornerMenuQ8Batch1
import Uniform2754ChainWarmProofTraceLagHornerMenuQ8Batch2
import Uniform2754ChainWarmProofTraceLagHornerMenuQ8Batch3
import Uniform2754ChainWarmProofTraceLagHornerMenuQ8Batch4
import Uniform2754ChainWarmProofTraceLagHornerMenuQ8Batch5
import Uniform2754ChainWarmProofTraceLagHornerMenuQ8Batch6
import Uniform2754ChainWarmProofTraceLagHornerMenuQ8Batch7
import Uniform2754ChainWarmProofTraceLagHornerMenuQ8Batch8
import Uniform2754ChainWarmProofTraceLagHornerMenuQ8Batch9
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
open Forward.RoundedRates.Send.Sleep
theorem fronts : ∀ x : Fin 16, x ≠ 0 → Front (owner8 x) (masked x) := by
  intro x
  fin_cases x
  · exact fun e => (e rfl).elim
  · exact fun _ => passF1
  · exact fun _ => passF2
  · exact fun _ => passF3
  · exact fun _ => passF4
  · exact fun _ => passF5
  · exact fun _ => passF6
  · exact fun _ => passF7
  · exact fun _ => passF8
  · exact fun _ => passF9
  · exact fun _ => passF10
  · exact fun _ => passF11
  · exact fun _ => passF12
  · exact fun _ => passF13
  · exact fun _ => passF14
  · exact fun _ => passF15

theorem frontMenu (d : Fin 4) (m : Mask) (h : m ∈ Bands.first d) : Front d m := by
  rw [←maskSlot_ok m] at h ⊢
  obtain ⟨e, rfl⟩ := ordered (maskSlot m) d h
  exact fronts _ e

theorem rears : ∀ x : Fin 16, Back 0 (masked x) := by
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

theorem backMenu (w : Mask) (n : ℕ) (hn : n ≤ 5 ∨ n = 8) : Back (lateClass w n) w := by
  by_cases e : lateClass w n = 0
  · rw [e,←maskSlot_ok w]
    exact rears _
  by_cases h : isolated w
  · rw [lateClass,if_pos h] at e ⊢
    obtain ⟨i,hi,rfl⟩ := h
    rw [show min 11 n = n by omega]
    have z : i=2 ∨ i=3 := by omega
    rcases z with rfl|rfl
    · rw [←show masked 4 = ({2} : Mask) by decide +kernel]
      rcases (show n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=8 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
      · exact passG4L1
      · exact passG4L2
      · exact passG4L3
      · exact passG4L4
      · exact passG4L5
      · exact passG4L8
    · rw [←show masked 8 = ({3} : Mask) by decide +kernel]
      rcases (show n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=8 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
      · exact passG8L1
      · exact passG8L2
      · exact passG8L3
      · exact passG8L4
      · exact passG8L5
      · exact passG8L8
  · simp [lateClass,h] at e

theorem validCap (n : ℕ) (hn : n ≤ 8) : Forward.RoundedRates.Send.Sleep.capAt 8 n ≤ 5 ∨ Forward.RoundedRates.Send.Sleep.capAt 8 n = 8 := by
  unfold Forward.RoundedRates.Send.Sleep.capAt blockLimit
  split_ifs <;> omega

#print axioms frontMenu
#print axioms backMenu
