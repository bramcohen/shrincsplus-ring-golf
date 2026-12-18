import Uniform2754ChainWarmProofTraceLagBundle
import Uniform2754ChainWarmProofTraceLagMoment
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

namespace Forward.RoundedRates.Send
namespace Sleep
open Send.Shared
open WarmCore.Intake.Light
open _root_.Uniform2754.Small.Packed (limb polynomial_limb)


theorem blendMoment (B : WarmCore.Cube) (q d count a h r y b : ℕ) (R : List (Lag.Point × ℕ)) :
    Lag.moment B q d count a h R r y b = blend (q-(count+a)) (b^r) y
      (fun l p => Lag.batch B q d count p l a h R r b) := by
  induction R with
  | nil => simp [Lag.moment,Lag.batch,Lag.full,blend]
  | cons s R ih =>
    simp only [Lag.moment,Lag.batch,Lag.full,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,blendEarly,blendMul,blendAdd]

def powerAt (B : WarmCore.Cube) (q d count a h y p i : ℕ) (R : List (Lag.Point × ℕ)) :=
  ∑ l ∈ range (q-(count+a)+1),valueAt B q d count p l a h R i * y^l

def momentPoly (B : WarmCore.Cube) (q d count a h r y : ℕ) (R : List (Lag.Point × ℕ)) : ℕ[X] :=
  ∑ p ∈ range (q-(count+a)+1),∑ i ∈ range r,
    Polynomial.C (powerAt B q d count a h y p i R) * Polynomial.X ^ (i+r*p)

theorem momentEq (B : WarmCore.Cube) (q d count a h r y b : ℕ) (R : List (Lag.Point × ℕ)) :
    Lag.moment B q d count a h R r y b = (momentPoly B q d count a h r y R).eval b := by
  simp only [blendMoment,blend,fullMix,sum_mul,momentPoly,eval_finsetSum,eval_mul,eval_C,
    eval_pow,eval_X,powerAt,pow_add,pow_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro l _
  ring

theorem readMoment (B : WarmCore.Cube) (q d count a h r y b : ℕ) (R : List (Lag.Point × ℕ))
    (ok : Lag.moment B q d count a h R r y 1 < b)
    (p i : ℕ) (hp : p < q-(count+a)+1) (hi : i<r) :
    limb b (Lag.moment B q d count a h R r y b) (i+r*p) =
      powerAt B q d count a h y p i R := by
  rw [momentEq] at ok ⊢
  rw [polynomial_limb _ _ ok]
  simp only [momentPoly,finsetSum_coeff,coeff_C_mul_X_pow]
  rw [sum_eq_single_of_mem p (mem_range.mpr hp)]
  · rw [sum_eq_single_of_mem i (mem_range.mpr hi)]
    · simp
    intro j hj hn
    split
    next e =>
      first | exact False.elim (hn (codeSplit (mem_range.mp hj) hi e).2)
            | exact False.elim (hn (codeSplit hi (mem_range.mp hj) e).2.symm)
    rfl
  intro z _ hn
  apply sum_eq_zero
  intro j hj
  split
  next e =>
    first | exact False.elim (hn (codeSplit (mem_range.mp hj) hi e).1)
          | exact False.elim (hn (codeSplit hi (mem_range.mp hj) e).1.symm)
  rfl

theorem twoMoments (N : ℕ) (w : ℕ → ℕ) (f : ℕ → ℚ) (z m : ℚ)
    (h : ∀ l ∈ range (N+1), f l ≤ z + ((2:ℚ)^l-1)*m) :
    ∑ l ∈ range (N+1), (w l:ℚ)*f l ≤
      (↑(∑ l ∈ range (N+1),w l * 1^l) : ℚ)*(z-m) +
      (↑(∑ l ∈ range (N+1),w l * 2^l) : ℚ)*m := by
  simp only [Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat,
    one_pow,mul_one,sum_mul,←sum_add_distrib]
  apply sum_le_sum
  intro l hl
  exact (mul_le_mul_of_nonneg_left (h l hl) (Nat.cast_nonneg _)).trans_eq (by ring)

#print axioms readMoment
#print axioms twoMoments
