import SourceThermal2752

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

def cellShift (q a p : ℕ) := 138 + 3*q + 2*a - p
def fullShift (q a p b : ℕ) := 202 + 8*b + 2*a + 3*q - p

theorem align (U R q a p c s y : ℕ) (hs : s ≤ a) (hc : c+p+s ≤ q) :
    ((U : ℚ) / 2^(bits s p y) * 2048^p) *
      ((R : ℚ) * 256^y / (2^74 * 8^(q-c-p-s))) / 2048^p =
    (↑(U * R * 8^c * 4^(a-s)) : ℚ) / 2^(cellShift q a p) := by
  let d := 138 + 5*s + 2*p + 3*(q-c-p-s)
  have h₁ : (2 : ℚ)^(bits s p y) * (2^74 * 8^(q-c-p-s)) = 256^y * 2^d := by
    rw [show (8 : ℚ) = 2^3 by norm_num,show (256 : ℚ) = 2^8 by norm_num]
    simp only [← pow_mul,← pow_add]
    congr 1
    unfold bits d
    omega
  have h₂ : (2 : ℚ)^(cellShift q a p) = 8^c * 4^(a-s) * 2^d := by
    rw [show (8 : ℚ) = 2^3 by norm_num,show (4 : ℚ) = 2^2 by norm_num]
    simp only [← pow_mul,← pow_add]
    congr 1
    unfold cellShift d
    omega
  calc
    _ = (U : ℚ) * R * 256^y / (2^(bits s p y) * (2^74 * 8^(q-c-p-s))) := by
      field_simp
      <;> ring
    _ = _ := by
      rw [h₁,h₂]
      push_cast
      field_simp
      <;> ring

theorem normalized (N D q K j b c p l s y : ℕ)
    (hj : j ≤ K) (hc : c ≤ j+b) (hs : s ≤ K-j)
    (hl : l ≤ q-K-b-p) (hq : K+b+p ≤ q) :
    restored N D s p y * thermalGrid q K j b c p l s y / 2048^p =
      (↑(feeGrid N (D+11*p) (bits s p y) *
        contracted c y (j+b-c) (K-j-s+l) (q-K-b-p-l) *
        8^c * 4^(K-j-s)) : ℚ) / 2^(cellShift q (K-j) p) := by
  rw [thermal_eq q K j b c p l s y hj hc hs hl hq]
  exact align _ _ q (K-j) p c s y hs (by omega)

theorem fits (q a p b : ℕ) (hq : q ≤ 28) (h : a+b ≤ q) :
    fullShift q a p b ≤ 510 := by
  unfold fullShift
  omega

theorem lanes (U V Z q a p b : ℕ) (hq : q ≤ 28) (h : a+b ≤ q) (hp : p ≤ q) :
    ((U : ℚ) / 2^32) * ((V : ℚ) / 2^(32+8*b)) *
      ((Z : ℚ) / 2^(cellShift q a p)) =
    (↑(U*V*Z*2^(512-fullShift q a p b)) : ℚ) / 2^512 := by
  have he := fits q a p b hq h
  have exp : (2 : ℚ)^512 = 2^32 * 2^(32+8*b) * 2^(cellShift q a p) *
      2^(512-fullShift q a p b) := by
    simp only [← pow_add]
    congr 1
    unfold fullShift cellShift at *
    omega
  rw [exp]
  push_cast
  field_simp
  <;> ring

#print axioms align
#print axioms normalized
#print axioms fits
#print axioms lanes
end FoldFees
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
