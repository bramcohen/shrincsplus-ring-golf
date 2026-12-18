import Uniform2754OrdinaryHistoryProbePickBandsMatrix
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial

def factor (v : Status) (u : ℕ) (A D : Prop) (n : ℚ) (b : Fin 11)
    (a : Fin (radix b.val)) (x : Masks.Mask) : ℚ[X] :=
  ∑ r ∈ (Paired.menu v u b.val).toFinset,
    C (lineWeight v A D n b a x r) * Polynomial.X^(if still v r then 1 else 0 : ℕ)

def three (u : ℕ) (b : Fin 11) (n : ℚ) (a : Fin (radix b.val)) (x : Masks.Mask)
    (k m t : ℕ) :=
  factor .centered u False False n b a x ^ k *
    factor .pending u True False n b a x ^ m *
    factor .pending u True True n b a x ^ t

theorem factorDegree (v : Status) (u : ℕ) (A D : Prop) (n : ℚ) (b : Fin 11)
    (a : Fin (radix b.val)) (x : Masks.Mask) (i : ℕ) :
    ((factor v u A D n b a x)^i).natDegree ≤ i := by
  refine (natDegree_pow_le).trans ?_
  have h : (factor v u A D n b a x).natDegree ≤ 1 := by
    refine natDegree_sum_le_of_forall_le _ _ ?_
    intro r _
    apply natDegree_mul_le.trans
    split <;> simp
  simpa using Nat.mul_le_mul_left i h

theorem threeDegree (u : ℕ) (b : Fin 11) (n : ℚ) (a : Fin (radix b.val)) (x : Masks.Mask)
    (k m t : ℕ) : (three u b n a x k m t).natDegree ≤ k+m+t :=
  natDegree_mul_le.trans (Nat.add_le_add
    (natDegree_mul_le.trans (Nat.add_le_add (factorDegree ..) (factorDegree ..))) (factorDegree ..))

theorem packaged (u : ℕ) (b : Fin 11) (n : ℚ) (a : Fin (radix b.val)) (x : Masks.Mask)
    (k m t : ℕ) :
    (three u b n a x k m t).eval₂ C8 tagD8 = powers u b n a x k (m+t) t := by
  change eval₂RingHom C8 tagD8 _ = _
  have ec (x : ℚ) : eval₂RingHom C8 tagD8 (C x) = C8 x := eval₂_C ..
  have ex : eval₂RingHom C8 tagD8 Polynomial.X = tagD8 := eval₂_X ..
  simp only [three,factor,powers,row,line,map_mul,map_pow,map_sum,ec,ex,Nat.add_sub_cancel]

def axis (u : ℕ) (b : Fin 11) (m : Mask) (n : ℚ) (k l t j : ℕ) :=
  avg fun a : Fin (radix b.val) => ∑ x : Masks.Mask,orientation m x *
    (three u b n a x k l t).coeff j

theorem unpack (u : ℕ) (b : Fin 11) (m : Mask) (n : ℚ) (k l t : ℕ) (F : ℕ → ℚ) :
    evalPowers u b m n k (l+t) t F =
      ∑ j ∈ range (k+l+t+1),axis u b m n k l t j * F j := by
  have h (a : Fin (radix b.val)) (x : Masks.Mask) :
      evaluateLine F (powers u b n a x k (l+t) t) =
        ∑ j ∈ range (k+l+t+1),(three u b n a x k l t).coeff j * F j := by
    rw [←packaged,eval₂_eq_sum_range' C8 (Nat.lt_succ_of_le (threeDegree u b n a x k l t)) tagD8,
      map_sum]
    exact sum_congr rfl fun i _ => oneEvaluate .. 
  simp only [evalPowers,axis,h,avg,mul_sum,←sum_div,div_mul_eq_mul_div,sum_mul]
  congr 1
  conv_lhs =>
    arg 2
    ext a
    rw [sum_comm]
  rw [sum_comm]
  simp [mul_assoc]

#print axioms unpack
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

variable {u : ℕ} {b : Fin 11} {m : Mask} {k l t : ℕ}

def plain (u : ℕ) (b : Fin 11) (m : Mask) (k l t j : ℕ) := axis u b m 1 k l t j
def splitTag (u : ℕ) (b : Fin 11) (m : Mask) (k l t j : ℕ) (z : Bool) :=
  if z then (axis u b m 2 k l t j - axis u b m 0 k l t j)/2 else axis u b m 0 k l t j

theorem unpackBoth (F : ℕ → ℕ → ℚ) :
    pairedMixed u b m k (l+t) t F =
     ∑ j ∈ range (k+l+t+1),
        (splitTag u b m k l t j false * F j 0 + splitTag u b m k l t j true * F j 1) := by
  simp only [pairedMixed,unpack,←sum_sub_distrib,sum_div,←sum_add_distrib,splitTag,if_true,
    Bool.false_eq_true,if_false]
  exact sum_congr rfl fun i _ => by ring

def Major (f a : ℕ → ℚ) (M : ℕ) := ∀ j ≤ M, max 0 (f j) ≤ a j

theorem roll (f a F V : ℕ → ℚ) {M : ℕ} (w : Major f a M)
    (ok : ∀ j ≤ M,0 ≤ F j ∧ F j ≤ V j) :
    max 0 (∑ j ∈ range (M+1),f j * F j) ≤ ∑ j ∈ range (M+1),a j * V j := by
  apply max_le
  · refine sum_nonneg fun j hj => ?_
    have hi := Nat.lt_succ_iff.mp (mem_range.mp hj)
    exact mul_nonneg ((le_max_left ..).trans (w j hi)) ((ok j hi).1.trans (ok j hi).2)
  refine sum_le_sum fun j hj => ?_
  have hi := Nat.lt_succ_iff.mp (mem_range.mp hj)
  exact mul_le_mul ((le_max_right ..).trans (w j hi)) (ok j hi).2
    (ok j hi).1 ((le_max_left ..).trans (w j hi))

theorem pairedRoll (a : ℕ → Bool → ℚ) (F V : ℕ → ℕ → ℚ)
    (w : ∀ z,Major (fun j => splitTag u b m k l t j z) (fun j => a j z) (k+l+t))
    (ok : ∀ j ≤ k+l+t, ∀ r ≤ 1,0 ≤ F j r ∧ F j r ≤ V j r) :
    max 0 (pairedMixed u b m k (l+t) t F) ≤
      ∑ j ∈ range (k+l+t+1),(a j false * V j 0 + a j true * V j 1) := by
  rw [unpackBoth,sum_add_distrib,sum_add_distrib]
  have x := roll _ _ _ _ (w false) (fun j hj => ok j hj 0 (by decide))
  have y := roll _ _ _ _ (w true) (fun j hj => ok j hj 1 (by decide))
  refine max_le ?_ (add_le_add ((le_max_right ..).trans x) ((le_max_right ..).trans y))
  exact add_nonneg ((le_max_left ..).trans x) ((le_max_left ..).trans y)

#print axioms pairedRoll
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
