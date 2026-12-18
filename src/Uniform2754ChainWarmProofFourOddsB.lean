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
theorem front9 : Front 0 (masked 9) := by
  have z : masked 9 = ({0,3} : Mask) := by decide +kernel
  rw [z]
  have tab : ∀ a h : Fin 5,h.val ≤ a.val →
      frontRow 4 0 0 ({0,3} : Mask) false a.val h.val ≤ upF ({0,3} : Mask).card a.val h.val := by decide +kernel
  intro c a h hh
  have stable (x : ℕ) (m : Mask) : frontRow 4 0 x m false = frontRow 4 0 0 m false := by
    funext a h
    simp only [frontRow,show ¬(13 ≤ 4 ∧ false = true) by decide,if_false,initialRows,
      show (2:ℕ)^((0:Fin 4).val+1)-2=0 by decide,Nat.mul_zero]
  rw [stable c.val]
  exact tab a h hh
#print axioms front9
theorem front11 : Front 0 (masked 11) := by
  have z : masked 11 = ({0,1,3} : Mask) := by decide +kernel
  rw [z]
  have tab : ∀ a h : Fin 5,h.val ≤ a.val →
      frontRow 4 0 0 ({0,1,3} : Mask) false a.val h.val ≤ upF ({0,1,3} : Mask).card a.val h.val := by decide +kernel
  intro c a h hh
  have stable (x : ℕ) (m : Mask) : frontRow 4 0 x m false = frontRow 4 0 0 m false := by
    funext a h
    simp only [frontRow,show ¬(13 ≤ 4 ∧ false = true) by decide,if_false,initialRows,
      show (2:ℕ)^((0:Fin 4).val+1)-2=0 by decide,Nat.mul_zero]
  rw [stable c.val]
  exact tab a h hh
#print axioms front11
theorem front13 : Front 0 (masked 13) := by
  have z : masked 13 = ({0,2,3} : Mask) := by decide +kernel
  rw [z]
  have tab : ∀ a h : Fin 5,h.val ≤ a.val →
      frontRow 4 0 0 ({0,2,3} : Mask) false a.val h.val ≤ upF ({0,2,3} : Mask).card a.val h.val := by decide +kernel
  intro c a h hh
  have stable (x : ℕ) (m : Mask) : frontRow 4 0 x m false = frontRow 4 0 0 m false := by
    funext a h
    simp only [frontRow,show ¬(13 ≤ 4 ∧ false = true) by decide,if_false,initialRows,
      show (2:ℕ)^((0:Fin 4).val+1)-2=0 by decide,Nat.mul_zero]
  rw [stable c.val]
  exact tab a h hh
#print axioms front13
theorem front15 : Front 0 (masked 15) := by
  have z : masked 15 = ({0,1,2,3} : Mask) := by decide +kernel
  rw [z]
  have tab : ∀ a h : Fin 5,h.val ≤ a.val →
      frontRow 4 0 0 ({0,1,2,3} : Mask) false a.val h.val ≤ upF ({0,1,2,3} : Mask).card a.val h.val := by decide +kernel
  intro c a h hh
  have stable (x : ℕ) (m : Mask) : frontRow 4 0 x m false = frontRow 4 0 0 m false := by
    funext a h
    simp only [frontRow,show ¬(13 ≤ 4 ∧ false = true) by decide,if_false,initialRows,
      show (2:ℕ)^((0:Fin 4).val+1)-2=0 by decide,Nat.mul_zero]
  rw [stable c.val]
  exact tab a h hh
#print axioms front15
