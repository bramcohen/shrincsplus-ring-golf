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
theorem front1 : Front 0 (masked 1) := by
  have z : masked 1 = ({0} : Mask) := by decide +kernel
  rw [z]
  have tab : ∀ a h : Fin 5,h.val ≤ a.val →
      frontRow 4 0 0 ({0} : Mask) false a.val h.val ≤ upF ({0} : Mask).card a.val h.val := by decide +kernel
  intro c a h hh
  have stable (x : ℕ) (m : Mask) : frontRow 4 0 x m false = frontRow 4 0 0 m false := by
    funext a h
    simp only [frontRow,show ¬(13 ≤ 4 ∧ false = true) by decide,if_false,initialRows,
      show (2:ℕ)^((0:Fin 4).val+1)-2=0 by decide,Nat.mul_zero]
  rw [stable c.val]
  exact tab a h hh
#print axioms front1
theorem front3 : Front 0 (masked 3) := by
  have z : masked 3 = ({0,1} : Mask) := by decide +kernel
  rw [z]
  have tab : ∀ a h : Fin 5,h.val ≤ a.val →
      frontRow 4 0 0 ({0,1} : Mask) false a.val h.val ≤ upF ({0,1} : Mask).card a.val h.val := by decide +kernel
  intro c a h hh
  have stable (x : ℕ) (m : Mask) : frontRow 4 0 x m false = frontRow 4 0 0 m false := by
    funext a h
    simp only [frontRow,show ¬(13 ≤ 4 ∧ false = true) by decide,if_false,initialRows,
      show (2:ℕ)^((0:Fin 4).val+1)-2=0 by decide,Nat.mul_zero]
  rw [stable c.val]
  exact tab a h hh
#print axioms front3
theorem front5 : Front 0 (masked 5) := by
  have z : masked 5 = ({0,2} : Mask) := by decide +kernel
  rw [z]
  have tab : ∀ a h : Fin 5,h.val ≤ a.val →
      frontRow 4 0 0 ({0,2} : Mask) false a.val h.val ≤ upF ({0,2} : Mask).card a.val h.val := by decide +kernel
  intro c a h hh
  have stable (x : ℕ) (m : Mask) : frontRow 4 0 x m false = frontRow 4 0 0 m false := by
    funext a h
    simp only [frontRow,show ¬(13 ≤ 4 ∧ false = true) by decide,if_false,initialRows,
      show (2:ℕ)^((0:Fin 4).val+1)-2=0 by decide,Nat.mul_zero]
  rw [stable c.val]
  exact tab a h hh
#print axioms front5
theorem front7 : Front 0 (masked 7) := by
  have z : masked 7 = ({0,1,2} : Mask) := by decide +kernel
  rw [z]
  have tab : ∀ a h : Fin 5,h.val ≤ a.val →
      frontRow 4 0 0 ({0,1,2} : Mask) false a.val h.val ≤ upF ({0,1,2} : Mask).card a.val h.val := by decide +kernel
  intro c a h hh
  have stable (x : ℕ) (m : Mask) : frontRow 4 0 x m false = frontRow 4 0 0 m false := by
    funext a h
    simp only [frontRow,show ¬(13 ≤ 4 ∧ false = true) by decide,if_false,initialRows,
      show (2:ℕ)^((0:Fin 4).val+1)-2=0 by decide,Nat.mul_zero]
  rw [stable c.val]
  exact tab a h hh
#print axioms front7
