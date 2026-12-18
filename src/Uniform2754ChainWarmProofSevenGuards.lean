import Uniform2754ChainWarmProofSevenBatchOdds
import Uniform2754ChainWarmProofSevenBatchTwo
import Uniform2754ChainWarmProofSevenBatchFour
import Uniform2754ChainWarmProofSevenBatchTen
import Uniform2754ChainWarmProofSevenBatchTwelve
import Uniform2754ChainWarmProofSevenRear0
import Uniform2754ChainWarmProofSevenRear4
import Uniform2754ChainWarmProofSevenRear8
import Uniform2754ChainWarmProofSevenRear12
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

namespace SevenPool
def owner (x : Fin 16) : Fin 4 :=
  if x.val.testBit 0 then 0 else if x.val.testBit 1 then 1 else if x.val.testBit 2 then 2 else 3

theorem ordering : ∀ (x : Fin 16) (d : Fin 4), masked x ∈ Bands.first d → x ≠ 0 ∧ owner x = d := by
  decide +kernel

theorem fronts : ∀ x : Fin 16, x ≠ 0 → Front (owner x) (masked x) := by
  intro x
  fin_cases x
  · exact fun e => (e rfl).elim
  · exact fun _ => front1
  · exact fun _ => front2
  · exact fun _ => front3
  · exact fun _ => front4
  · exact fun _ => front5
  · exact fun _ => front6
  · exact fun _ => front7
  · exact fun _ => front8
  · exact fun _ => front9
  · exact fun _ => front10
  · exact fun _ => front11
  · exact fun _ => front12
  · exact fun _ => front13
  · exact fun _ => front14
  · exact fun _ => front15

theorem frontMenu (d : Fin 4) (m : Mask) (h : m ∈ Bands.first d) : Front d m := by
  rw [←maskSlot_ok m] at h ⊢
  obtain ⟨e, rfl⟩ := ordering (maskSlot m) d h
  exact fronts _ e

#print axioms frontMenu





theorem rears : ∀ x : Fin 16, Rear 0 (masked x) := by
  intro x
  fin_cases x
  · exact r0c0
  · exact r1c0
  · exact r2c0
  · exact r3c0
  · exact r4c0
  · exact r5c0
  · exact r6c0
  · exact r7c0
  · exact r8c0
  · exact r9c0
  · exact r10c0
  · exact r11c0
  · exact r12c0
  · exact r13c0
  · exact r14c0
  · exact r15c0

theorem backMenu (w : Mask) (n : ℕ) (hn : n ≤ 5) : Rear (lateClass w n) w := by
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
      rcases (show n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 by omega) with rfl|rfl|rfl|rfl|rfl
      · exact r4c1
      · exact r4c2
      · exact r4c3
      · exact r4c4
      exact r4c5
    rw [←show masked 8 = ({3} : Mask) by decide +kernel]
    rcases (show n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 by omega) with rfl|rfl|rfl|rfl|rfl
    · exact r8c1
    · exact r8c2
    · exact r8c3
    · exact r8c4
    exact r8c5
  · simp [lateClass,h] at e

#print axioms backMenu






