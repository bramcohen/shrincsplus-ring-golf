import Uniform2754ChainRadiusProofJointShiftMenu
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



def rowUnit (R n : ℕ) := 4096^n * (8 * 23120^(n+1) * R)

def rowWeight (n u : ℕ) (w : Window) (j : ℕ) :=
  let E := j%(n+1)
  let L := j/(n+1)
  let z := _root_.Alias29.Radix.unpack (Paired.Duty.RefinedGate.capBase w u 7 n) (Paired.Duty.RefinedGate.capCode w u 7 n) j
  if w.k+w.x+E+L ≤ n then
    z * 4096^(n-(E+L)) * 23120^(n-(w.k+E+L)) else 0

def rowPrice (R : ℕ) (i : Fin 3) (n : ℕ) (d : Fin 4) (inc fst : Bool) (w : Window) :=
  ∑ j ∈ range ((n+1)^2), rowWeight n (Event.width i) w j *
    menuInteger R i n d inc fst w (j%(n+1)) (j/(n+1))

theorem rowScale (R n k E L z x : ℕ) (h : k+E+L ≤ n) :
    (z:ℚ) / 4096^(E+L) * ((x:ℚ) / ((8 * 23120^(k+E+L+1) * R:ℕ):ℚ)) =
      ((z * 4096^(n-(E+L)) * 23120^(n-(k+E+L)) * x:ℕ):ℚ)/(rowUnit R n:ℚ) := by
  unfold rowUnit
  push_cast
  have h1 : (4096:ℚ)^n = 4096^(n-(E+L))*4096^(E+L) := by
    rw [←pow_add,Nat.sub_add_cancel (by omega)]
  have h2 : (23120:ℚ)^(n+1) = 23120^(n-(k+E+L))*23120^(k+E+L+1) := by
    rw [←pow_add,←add_assoc,Nat.sub_add_cancel h]
  rw [h1,h2]
  by_cases zR : R=0
  · simp [zR]
  have pos : 0 < R := Nat.pos_of_ne_zero zR
  field_simp

theorem rowPriceEq (R : ℕ) (i : Fin 3) (n : ℕ) (d : Fin 4) (inc fst : Bool) (w : Window) :
    Paired.Duty.refinedTable (Event.width i) n (familyMenus R (oneBook R) i n d) inc fst w =
      (rowPrice R i n d inc fst w:ℚ) / rowUnit R n := by
  simp only [Paired.Duty.refinedTable,Paired.row,Paired.Duty.quote,rowPrice,Nat.cast_sum,sum_div]
  refine sum_congr rfl fun j _ => ?_
  simp only [rowWeight]
  split
  · rename_i h
    rw [menuIntegerEq,max_eq_right (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
    rw [show Reentry.den (Event.width i) 7 = 4096 from rfl,Nat.cast_ofNat]
    exact rowScale _ _ _ _ _ _ _ (by omega)
  simp
#print axioms rowPriceEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

