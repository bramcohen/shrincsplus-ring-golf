import Uniform2754ChainWarmProofFour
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

namespace FourPool
theorem front2C0 : ∀ a h : Fin 5,h.val ≤ a.val →
    frontRow 4 1 0 (masked 2) false a.val h.val ≤ upF (masked 2).card a.val h.val := by
  have z : masked 2 = ({1} : Mask) := by decide +kernel
  rw [z]
  decide +kernel

theorem front2C1 : ∀ a h : Fin 5,h.val ≤ a.val →
    frontRow 4 1 1 (masked 2) false a.val h.val ≤ upF (masked 2).card a.val h.val := by
  have z : masked 2 = ({1} : Mask) := by decide +kernel
  rw [z]
  decide +kernel

theorem front2C2 : ∀ a h : Fin 5,h.val ≤ a.val →
    frontRow 4 1 2 (masked 2) false a.val h.val ≤ upF (masked 2).card a.val h.val := by
  have z : masked 2 = ({1} : Mask) := by decide +kernel
  rw [z]
  decide +kernel

theorem front2C3 : ∀ a h : Fin 5,h.val ≤ a.val →
    frontRow 4 1 3 (masked 2) false a.val h.val ≤ upF (masked 2).card a.val h.val := by
  have z : masked 2 = ({1} : Mask) := by decide +kernel
  rw [z]
  decide +kernel

theorem front2C4 : ∀ a h : Fin 5,h.val ≤ a.val →
    frontRow 4 1 4 (masked 2) false a.val h.val ≤ upF (masked 2).card a.val h.val := by
  have z : masked 2 = ({1} : Mask) := by decide +kernel
  rw [z]
  decide +kernel

theorem front2 : Front 1 (masked 2) := by
  intro c a h hh
  fin_cases c
  · exact front2C0 a h hh
  · exact front2C1 a h hh
  · exact front2C2 a h hh
  · exact front2C3 a h hh
  · exact front2C4 a h hh
#print axioms front2
theorem front4C0 : ∀ a h : Fin 5,h.val ≤ a.val →
    frontRow 4 2 0 (masked 4) false a.val h.val ≤ upF (masked 4).card a.val h.val := by
  have z : masked 4 = ({2} : Mask) := by decide +kernel
  rw [z]
  decide +kernel

theorem front4C1 : ∀ a h : Fin 5,h.val ≤ a.val →
    frontRow 4 2 1 (masked 4) false a.val h.val ≤ upF (masked 4).card a.val h.val := by
  have z : masked 4 = ({2} : Mask) := by decide +kernel
  rw [z]
  decide +kernel

theorem front4C2 : ∀ a h : Fin 5,h.val ≤ a.val →
    frontRow 4 2 2 (masked 4) false a.val h.val ≤ upF (masked 4).card a.val h.val := by
  have z : masked 4 = ({2} : Mask) := by decide +kernel
  rw [z]
  decide +kernel

theorem front4C3 : ∀ a h : Fin 5,h.val ≤ a.val →
    frontRow 4 2 3 (masked 4) false a.val h.val ≤ upF (masked 4).card a.val h.val := by
  have z : masked 4 = ({2} : Mask) := by decide +kernel
  rw [z]
  decide +kernel

theorem front4C4 : ∀ a h : Fin 5,h.val ≤ a.val →
    frontRow 4 2 4 (masked 4) false a.val h.val ≤ upF (masked 4).card a.val h.val := by
  have z : masked 4 = ({2} : Mask) := by decide +kernel
  rw [z]
  decide +kernel

theorem front4 : Front 2 (masked 4) := by
  intro c a h hh
  fin_cases c
  · exact front4C0 a h hh
  · exact front4C1 a h hh
  · exact front4C2 a h hh
  · exact front4C3 a h hh
  · exact front4C4 a h hh
#print axioms front4
theorem front6C0 : ∀ a h : Fin 5,h.val ≤ a.val →
    frontRow 4 1 0 (masked 6) false a.val h.val ≤ upF (masked 6).card a.val h.val := by
  have z : masked 6 = ({1,2} : Mask) := by decide +kernel
  rw [z]
  decide +kernel

theorem front6C1 : ∀ a h : Fin 5,h.val ≤ a.val →
    frontRow 4 1 1 (masked 6) false a.val h.val ≤ upF (masked 6).card a.val h.val := by
  have z : masked 6 = ({1,2} : Mask) := by decide +kernel
  rw [z]
  decide +kernel

theorem front6C2 : ∀ a h : Fin 5,h.val ≤ a.val →
    frontRow 4 1 2 (masked 6) false a.val h.val ≤ upF (masked 6).card a.val h.val := by
  have z : masked 6 = ({1,2} : Mask) := by decide +kernel
  rw [z]
  decide +kernel

theorem front6C3 : ∀ a h : Fin 5,h.val ≤ a.val →
    frontRow 4 1 3 (masked 6) false a.val h.val ≤ upF (masked 6).card a.val h.val := by
  have z : masked 6 = ({1,2} : Mask) := by decide +kernel
  rw [z]
  decide +kernel

theorem front6C4 : ∀ a h : Fin 5,h.val ≤ a.val →
    frontRow 4 1 4 (masked 6) false a.val h.val ≤ upF (masked 6).card a.val h.val := by
  have z : masked 6 = ({1,2} : Mask) := by decide +kernel
  rw [z]
  decide +kernel

theorem front6 : Front 1 (masked 6) := by
  intro c a h hh
  fin_cases c
  · exact front6C0 a h hh
  · exact front6C1 a h hh
  · exact front6C2 a h hh
  · exact front6C3 a h hh
  · exact front6C4 a h hh
#print axioms front6
theorem front8C0 : ∀ a h : Fin 5,h.val ≤ a.val →
    frontRow 4 3 0 (masked 8) false a.val h.val ≤ upF (masked 8).card a.val h.val := by
  have z : masked 8 = ({3} : Mask) := by decide +kernel
  rw [z]
  decide +kernel

theorem front8C1 : ∀ a h : Fin 5,h.val ≤ a.val →
    frontRow 4 3 1 (masked 8) false a.val h.val ≤ upF (masked 8).card a.val h.val := by
  have z : masked 8 = ({3} : Mask) := by decide +kernel
  rw [z]
  decide +kernel

theorem front8C2 : ∀ a h : Fin 5,h.val ≤ a.val →
    frontRow 4 3 2 (masked 8) false a.val h.val ≤ upF (masked 8).card a.val h.val := by
  have z : masked 8 = ({3} : Mask) := by decide +kernel
  rw [z]
  decide +kernel

theorem front8C3 : ∀ a h : Fin 5,h.val ≤ a.val →
    frontRow 4 3 3 (masked 8) false a.val h.val ≤ upF (masked 8).card a.val h.val := by
  have z : masked 8 = ({3} : Mask) := by decide +kernel
  rw [z]
  decide +kernel

theorem front8C4 : ∀ a h : Fin 5,h.val ≤ a.val →
    frontRow 4 3 4 (masked 8) false a.val h.val ≤ upF (masked 8).card a.val h.val := by
  have z : masked 8 = ({3} : Mask) := by decide +kernel
  rw [z]
  decide +kernel

theorem front8 : Front 3 (masked 8) := by
  intro c a h hh
  fin_cases c
  · exact front8C0 a h hh
  · exact front8C1 a h hh
  · exact front8C2 a h hh
  · exact front8C3 a h hh
  · exact front8C4 a h hh
#print axioms front8
theorem front10C0 : ∀ a h : Fin 5,h.val ≤ a.val →
    frontRow 4 1 0 (masked 10) false a.val h.val ≤ upF (masked 10).card a.val h.val := by
  have z : masked 10 = ({1,3} : Mask) := by decide +kernel
  rw [z]
  decide +kernel

theorem front10C1 : ∀ a h : Fin 5,h.val ≤ a.val →
    frontRow 4 1 1 (masked 10) false a.val h.val ≤ upF (masked 10).card a.val h.val := by
  have z : masked 10 = ({1,3} : Mask) := by decide +kernel
  rw [z]
  decide +kernel

theorem front10C2 : ∀ a h : Fin 5,h.val ≤ a.val →
    frontRow 4 1 2 (masked 10) false a.val h.val ≤ upF (masked 10).card a.val h.val := by
  have z : masked 10 = ({1,3} : Mask) := by decide +kernel
  rw [z]
  decide +kernel

theorem front10C3 : ∀ a h : Fin 5,h.val ≤ a.val →
    frontRow 4 1 3 (masked 10) false a.val h.val ≤ upF (masked 10).card a.val h.val := by
  have z : masked 10 = ({1,3} : Mask) := by decide +kernel
  rw [z]
  decide +kernel

theorem front10C4 : ∀ a h : Fin 5,h.val ≤ a.val →
    frontRow 4 1 4 (masked 10) false a.val h.val ≤ upF (masked 10).card a.val h.val := by
  have z : masked 10 = ({1,3} : Mask) := by decide +kernel
  rw [z]
  decide +kernel

theorem front10 : Front 1 (masked 10) := by
  intro c a h hh
  fin_cases c
  · exact front10C0 a h hh
  · exact front10C1 a h hh
  · exact front10C2 a h hh
  · exact front10C3 a h hh
  · exact front10C4 a h hh
#print axioms front10
theorem front12C0 : ∀ a h : Fin 5,h.val ≤ a.val →
    frontRow 4 2 0 (masked 12) false a.val h.val ≤ upF (masked 12).card a.val h.val := by
  have z : masked 12 = ({2,3} : Mask) := by decide +kernel
  rw [z]
  decide +kernel

theorem front12C1 : ∀ a h : Fin 5,h.val ≤ a.val →
    frontRow 4 2 1 (masked 12) false a.val h.val ≤ upF (masked 12).card a.val h.val := by
  have z : masked 12 = ({2,3} : Mask) := by decide +kernel
  rw [z]
  decide +kernel

theorem front12C2 : ∀ a h : Fin 5,h.val ≤ a.val →
    frontRow 4 2 2 (masked 12) false a.val h.val ≤ upF (masked 12).card a.val h.val := by
  have z : masked 12 = ({2,3} : Mask) := by decide +kernel
  rw [z]
  decide +kernel

theorem front12C3 : ∀ a h : Fin 5,h.val ≤ a.val →
    frontRow 4 2 3 (masked 12) false a.val h.val ≤ upF (masked 12).card a.val h.val := by
  have z : masked 12 = ({2,3} : Mask) := by decide +kernel
  rw [z]
  decide +kernel

theorem front12C4 : ∀ a h : Fin 5,h.val ≤ a.val →
    frontRow 4 2 4 (masked 12) false a.val h.val ≤ upF (masked 12).card a.val h.val := by
  have z : masked 12 = ({2,3} : Mask) := by decide +kernel
  rw [z]
  decide +kernel

theorem front12 : Front 2 (masked 12) := by
  intro c a h hh
  fin_cases c
  · exact front12C0 a h hh
  · exact front12C1 a h hh
  · exact front12C2 a h hh
  · exact front12C3 a h hh
  · exact front12C4 a h hh
#print axioms front12
theorem front14C0 : ∀ a h : Fin 5,h.val ≤ a.val →
    frontRow 4 1 0 (masked 14) false a.val h.val ≤ upF (masked 14).card a.val h.val := by
  have z : masked 14 = ({1,2,3} : Mask) := by decide +kernel
  rw [z]
  decide +kernel

theorem front14C1 : ∀ a h : Fin 5,h.val ≤ a.val →
    frontRow 4 1 1 (masked 14) false a.val h.val ≤ upF (masked 14).card a.val h.val := by
  have z : masked 14 = ({1,2,3} : Mask) := by decide +kernel
  rw [z]
  decide +kernel

theorem front14C2 : ∀ a h : Fin 5,h.val ≤ a.val →
    frontRow 4 1 2 (masked 14) false a.val h.val ≤ upF (masked 14).card a.val h.val := by
  have z : masked 14 = ({1,2,3} : Mask) := by decide +kernel
  rw [z]
  decide +kernel

theorem front14C3 : ∀ a h : Fin 5,h.val ≤ a.val →
    frontRow 4 1 3 (masked 14) false a.val h.val ≤ upF (masked 14).card a.val h.val := by
  have z : masked 14 = ({1,2,3} : Mask) := by decide +kernel
  rw [z]
  decide +kernel

theorem front14C4 : ∀ a h : Fin 5,h.val ≤ a.val →
    frontRow 4 1 4 (masked 14) false a.val h.val ≤ upF (masked 14).card a.val h.val := by
  have z : masked 14 = ({1,2,3} : Mask) := by decide +kernel
  rw [z]
  decide +kernel

theorem front14 : Front 1 (masked 14) := by
  intro c a h hh
  fin_cases c
  · exact front14C0 a h hh
  · exact front14C1 a h hh
  · exact front14C2 a h hh
  · exact front14C3 a h hh
  · exact front14C4 a h hh
#print axioms front14
