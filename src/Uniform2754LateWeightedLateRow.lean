import Uniform2754LateWeightedCharges
import Uniform2754LateWeightedDyadic

/-! A single tariff covers all projected classes at one late date. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

open _root_.Uniform2754.EndColumn Finset
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
open ProjBill
open OrbitLimits.Suffix.AnyCut.Forest.Physical (span)
namespace LateRow
open scoped Classical

abbrev Index := Σ _ : Fin 9, ℕ
def pairs (n h : ℕ) : Finset Index := univ.sigma (sizesB n h)
def deg (h : ℕ) (i : Index) := degB h i.2
def copies (j : Fin 44) (h : ℕ) (i : Index) :=
  if orderedB j i.1 then 0 else shapeCount h i.2

def units (j : Fin 44) (n h : ℕ) (i : Index) :=
  copies j h i * 1024^2 * 2048^(n-deg h i) * (deg h i).factorial

def price (j : Fin 44) (h : ℕ) (x : ℚ) (i : Index) :=
  x * copies j h i / 2

def factor (T : ℚ) (n j : ℕ) := T * leafFactor n (j+1) * 2

theorem as_sum (T : ℚ) (n h : ℕ) (j : Fin 44) (M : ℕ → ℚ) :
    T * ∑ m : Fin 9, (if _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.ordered j m then 0 else projectedBill n j.val h m M) =
      ∑ i ∈ pairs n h, price j h (factor T n j.val) i * M (deg h i) := by
  rw [pairs,sum_sigma,mul_sum]
  refine sum_congr rfl fun m _ => ?_
  by_cases ho : _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.ordered j m
  · rw [if_pos ho]
    simp only [price,copies,if_pos (show orderedB j m from ho),Nat.cast_zero,mul_zero,zero_div,zero_mul,sum_const_zero]
  · rw [if_neg ho,projectedBill,sizes_eq,sum_mul,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [degree_eq,price,factor,deg,copies,if_neg (show ¬ orderedB j m from ho)]
    ring

theorem deg_le (n h : ℕ) (i : Index) (hi : i ∈ pairs n h) : deg h i ≤ n :=
  (mem_filter.mp (mem_sigma.mp hi).2).2.2

theorem coeff_eq (k : Fin 3) (n h : ℕ) (j : Fin 44) (x : ℚ)
    (hg : degreeScale k.val (j.val+1) = 1) (i : Index) (hi : i ∈ pairs n h) :
    price j h x i * 2 * (degreeScale k.val (j.val+1) / 2048)^(deg h i) *
      ((deg h i).factorial:ℚ) = x / (1024^2 * 2048^n) * units j n h i := by
  rw [price,div_mul_cancel₀ _ (by norm_num : (2:ℚ) ≠ 0),hg,units]
  simpa only [pow_zero,div_one,Nat.sub_zero] using
    scale_term x (copies j h i) 0 (deg h i) n (by decide) (deg_le n h i hi)

#print axioms as_sum
#print axioms coeff_eq
end LateRow
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
