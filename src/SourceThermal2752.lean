import SourceFeeGrid2752

/-! SourceLean2752.md, Exact integer contraction before polynomial packing. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open PhysicalSum.ChainRim.PackedRow PhysicalSum.ChainRim.PackedRow.MenuDP
open Polynomial
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

namespace FoldFees

def priceTick (c i : ℕ) : ℕ :=
  if 6 ≤ c then (if i = 0 then 2^74 else 0) else tGrid c i

theorem grid_eq (c i : ℕ) :
    gridPrice c i = (priceTick c i : ℚ) * 256^i / 2^74 := by
  by_cases h : 6 ≤ c
  · by_cases hi : i = 0 <;> norm_num [gridPrice,priceTick,pulse0,h,hi]
  · simp [gridPrice,priceTick,h]

def coefficient (c y A B C u v w : ℕ) :=
  A.choose u * B.choose v * C.choose w * 8^u * 4^v *
    8^(A+B+C-(u+v+w)) * priceTick c (y+u+v+w)

def contracted (c y A B C : ℕ) :=
  ∑ u ∈ range (A+1), ∑ v ∈ range (B+1), ∑ w ∈ range (C+1),
    coefficient c y A B C u v w

theorem term_eq (c y A B C u v w : ℕ) (h : u+v+w ≤ A+B+C) :
    (A.choose u : ℚ) * (8/2048)^u * ((B.choose v : ℚ) * (4/2048)^v *
      ((C.choose w : ℚ) * (1/2048)^w * gridPrice c (y+u+v+w))) =
    (coefficient c y A B C u v w : ℚ) * 256^y / (2^74 * 8^(A+B+C)) := by
  have split : (8 : ℚ)^(A+B+C) = 8^(A+B+C-(u+v+w)) * 8^(u+v+w) := by
    rw [← pow_add,Nat.sub_add_cancel h]
  rw [grid_eq,split,show (2048 : ℚ) = 8 * 256 by norm_num]
  simp only [coefficient,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,div_pow,mul_pow,one_pow,
    pow_add]
  field_simp
  <;> ring

theorem thermal_eq (q K j b c p l s y : ℕ)
    (hj : j ≤ K) (hc : c ≤ j+b) (hs : s ≤ K-j)
    (hl : l ≤ q-K-b-p) (hq : K+b+p ≤ q) :
    thermalGrid q K j b c p l s y =
      (contracted c y (j+b-c) (K-j-s+l) (q-K-b-p-l) : ℚ) * 256^y /
        (2^74 * 8^(q-c-p-s)) := by
  have ha : min (K+b-c+l-s) (j+b-c) = j+b-c := by omega
  have hb : K+b-c+l-s-(j+b-c) = K-j-s+l := by omega
  have hd : q-c-(p+s)-(K+b-c+l-s) = q-K-b-p-l := by omega
  have hn : q-c-p-s = (j+b-c)+(K-j-s+l)+(q-K-b-p-l) := by omega
  rw [thermalGrid_closed,ha,hb,hd,hn]
  simp only [contracted,Nat.cast_sum,Finset.sum_mul,Finset.sum_div]
  refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv =>
    Finset.sum_congr rfl fun w hw => ?_
  simp only [mem_range] at hu hv hw
  exact term_eq c y (j+b-c) (K-j-s+l) (q-K-b-p-l) u v w (by omega)

#print axioms grid_eq
#print axioms term_eq
#print axioms thermal_eq
end FoldFees
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
