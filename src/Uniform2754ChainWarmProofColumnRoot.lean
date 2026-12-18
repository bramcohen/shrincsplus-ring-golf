import Uniform2754ChainWarmProofColumn
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

namespace Narrow
open _root_.Uniform2754.Small.Packed (limb polynomial_limb)
open _root_.Uniform2754.ChainRimPack

namespace Root
set_option maxRecDepth 32000
set_option maxHeartbeats 24000000

def flat (p : Bucket) :=
  admissible p ∧ ∀ i : Fin p.size, (asLines p.rows i).mid.digits = 0 ∧
    (asLines p.rows i).right.digits = 0

theorem flats : (∀ x, flat (HistU16B0N0.catalogue x)) ∧
    (∀ x, flat (HistU16B0N2.catalogue x)) := by
  unfold flat admissible
  decide +kernel

theorem vanish (p : Bucket) (ok : flat p) (k m t : ℕ) (h : 0 < m+t) :
    narrow p k m t = 0 := by
  unfold narrow
  rw [rangeFold]
  apply sum_eq_zero
  intro i _
  have e := ok.2 i
  rcases Nat.eq_zero_or_pos m with hm|hm
  · have ht : t ≠ 0 := by omega
    simp [term,e.2,zero_pow ht]
  simp [term,e.1,zero_pow (Nat.ne_of_gt hm)]

theorem noNumerator (P : Catalogue) (ok : ∀ x, flat (P x))
    {k m t j : ℕ} (hq : k+m+t≤28) (hj : j≤k+m+t) (hm : 0 < m + t) (x : Fin 16) :
    numerator P (decide (t=0)) (k+m+t) m t j x = 0 := by
  rw [numeratorEq P (fun i => (ok i).1) hq (by rfl : k+m+t=k+m+t) hj _ (by simp)]
  have z (i : Fin 16) := vanish (P i) (ok i) k m t hm
  unfold smallNumerator
  generalize List.finRange 16 = xs
  induction xs with
  | nil => simp
  | cons x xs ih => rw [List.map_cons,List.sum_cons,ih,z]; simp [wordLimb]

theorem noRootArrivals (unit u k n t j : ℕ) (m : Mask) (tag : Bool)
    (h : k+n ≤ 28) (hp : 0 < n) (ht : t ≤ n) (hj : j ≤ k+n) :
    lanes shelf unit u 0 m k n t j tag = 0 := by
  have zero (P : Catalogue) (ok : ∀ x, flat (P x)) :
      numerator P (decide (t=0)) (k+n) (n-t) t j (maskSlot m) = 0 := by
    have z := noNumerator P ok (k:=k) (m:=n-t) (t:=t) (j:=j)
      (by omega) (by omega) (by omega) (maskSlot m)
    rwa [show k+(n-t)+t=k+n by omega] at z
  have zz (d : ℕ) : upwards 0 d unit = 0 := by
    simp only [upwards, Int.toNat_zero, zero_mul, zero_add]
    cases d with
    | zero => simp
    | succ i => exact Nat.div_eq_of_lt (by omega)
  simp [lanes,splitPrice,shelf,zero _ flats.1,zero _ flats.2,lane,zz]

#print axioms noRootArrivals
