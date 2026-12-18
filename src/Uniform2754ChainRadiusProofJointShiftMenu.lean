import Uniform2754ChainRadiusProofJointShiftPool
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint


set_option exponentiation.threshold 1500000


def flagCost (R : ℕ) (i : Fin 3) (n : ℕ) (d : Fin 4) (incoming first : Bool)
    (w : Window) (E L : ℕ) (a : Flags) := LatePair.Joint.pooled R (Event.width i) w.k
      (fun t => if t then L else E) n d incoming first (E+L) (upperProfile n d w E L a)

def menuUnit (R : ℕ) (w : Window) (E L : ℕ) :=
  8 * 23120^(w.k+E+L+1) * R

theorem flagCostEq (R : ℕ) (i : Fin 3) (n : ℕ) (d : Fin 4) (incoming first : Bool)
    (w : Window) (E L : ℕ) (a : Flags) :
    bookEntry R (oneBook R) i n d incoming first w E L a =
      (flagCost R i n d incoming first w E L a:ℚ)/menuUnit R w E L := by
  unfold bookEntry flagCost menuUnit
  rw [LatePair.Joint.pooledEq]
  congr 1
  simp only [commonUnit,populationSize,Bool.false_eq_true,if_false,if_true,
    show Paths.radix 7=1445 by decide,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  rw [show (23120:ℚ)=16*1445 by norm_num,pow_succ,mul_pow]
  ring

def menuInteger (R : ℕ) (i : Fin 3) (n : ℕ) (d : Fin 4) (incoming first : Bool)
    (w : Window) (E L : ℕ) :=
  ((univ : Finset Flags).filter (billFlag n d w E L)).sup (flagCost R i n d incoming first w E L)

theorem menuIntegerEq (R : ℕ) (i : Fin 3) (n : ℕ) (d : Fin 4) (incoming first : Bool)
    (w : Window) (E L : ℕ) :
    familyMenus R (oneBook R) i n d incoming first w E L =
      (menuInteger R i n d incoming first w E L:ℚ)/menuUnit R w E L := by
  let S := (univ : Finset Flags).filter (billFlag n d w E L)
  let F := flagCost R i n d incoming first w E L
  let G := bookEntry R (oneBook R) i n d incoming first w E L
  unfold familyMenus menuInteger
  apply le_antisymm
  · refine max'_le _ _ _ (fun x hx => ?_)
    rcases mem_insert.mp hx with rfl|h
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    rw [flagCostEq]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.le_sup (f:=F) ha)) (Nat.cast_nonneg _)
  by_cases h : S.Nonempty
  · obtain ⟨a,ha,e⟩ := Finset.exists_mem_eq_sup S h F
    rw [show S.sup F = F a from e]
    rw [←flagCostEq]
    exact le_max' _ _ (mem_insert_of_mem (mem_image_of_mem G ha))
  have z := Finset.not_nonempty_iff_eq_empty.mp h
  rw [show S.sup F = 0 by rw [z];rfl,Nat.cast_zero,zero_div]
  exact le_max' _ _ (mem_insert_self ..)

#print axioms menuIntegerEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
