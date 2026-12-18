import Uniform2754ChainRadiusProofJointShiftWideFinal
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




open PhysicalSum.ChainRim
namespace WideFinal

def entry (C R : ℕ) (i : Fin 3) (n : ℕ) (d : Fin 4) (inc fst : Bool)
    (w : Window) (E L : ℕ) (a : Flags) :=
  price C R (Event.width i) w.k (fun t => if t then L else E) n d inc fst (E+L)
    (upperProfile n d w E L a)

def tariff (C R : ℕ) (i : Fin 3) (n : ℕ) (d : Fin 4) (inc fst : Bool)
    (w : Window) (E L : ℕ) :=
  ((univ : Finset Flags).filter (billFlag n d w E L)).sup (entry C R i n d inc fst w E L)

def invoice (C R : ℕ) (i : Fin 3) (n : ℕ) (d : Fin 4) (inc fst : Bool) (w : Window) :=
  ∑ j ∈ range ((n+1)^2), rowWeight n (Event.width i) w j *
    tariff C R i n d inc fst w (j%(n+1)) (j/(n+1))

theorem menuBound (C R : ℕ) (i : Fin 3) (n : ℕ) (d : Fin 4) (inc fst : Bool)
    (w : Window) (E L : ℕ) :
    menuInteger R i n d inc fst w E L ≤ tariff C R i n d inc fst w E L := by
  unfold menuInteger tariff
  refine Finset.sup_le fun a ha => le_trans ?_ (Finset.le_sup ha)
  exact covers C R (Event.width i) w.k (fun t => if t then L else E) n d inc fst (E+L)
    (upperProfile n d w E L a)

theorem rowBound (C R : ℕ) (i : Fin 3) (n : ℕ) (d : Fin 4)
    (inc fst : Bool) (w : Window) :
    rowPrice R i n d inc fst w ≤ invoice C R i n d inc fst w := by
  exact sum_le_sum fun j _ => Nat.mul_le_mul_left _ (menuBound C R i n d inc fst w _ _)

#print axioms rowBound
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
