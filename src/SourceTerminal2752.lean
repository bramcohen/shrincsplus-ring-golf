import SourceLanePeaks2752

/-! SourceLean2752.md, Exact dyadic terminal path. -/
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

set_option exponentiation.threshold 1500

theorem aligned (x y z e : ℕ) (he : e ≤ 278) :
    (x : ℚ) / 2^500 * ((y : ℚ) / 2^500 * ((z : ℚ) / 2^e)) =
      (↑(x*y*z*2^(278-e)) : ℚ) / 2^1278 := by
  have eq : (2 : ℚ)^1278 = 2^500 * (2^500 * 2^e) * 2^(278-e) := by
    simp only [← pow_add]
    congr 1
    omega
  rw [eq]
  push_cast
  field_simp
  <;> ring

variable (P : Shelf) (E : Catalogue) (u q : ℕ) (d : Fin 4)

def billNat (m : Mask) (k n b p l : ℕ) : ℕ :=
  if n < 26 ∧ b < 26 then
    ∑ j ∈ range (k+n+1), ∑ c ∈ range (j+b+1), ∑ v,
      frontPeak P u m k n j * rearPeak E v j b c *
        cellNat (raw q d m v (k+n) j b p) q (k+n) j b c p l *
        2^(278-cellShift q (k+n-j) p)
  else 0

theorem billNat_eq (m : Mask) (k n b p l : ℕ) (hq : q ≤ 28) (hk : k+n ≤ q) :
    bill q d m (lanes P (2^500) u) (finalLane E (2^500)) k n b p l =
      (billNat P E u q d m k n b p l : ℚ) / 2^1278 := by
  unfold bill billNat
  split_ifs
  · simp only [Nat.cast_sum,Finset.sum_div,Finset.mul_sum,frontPeak_eq,rearPeak_eq]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun v _ => ?_
    exact aligned _ _ _ (cellShift q (k+n-j) p) (by unfold cellShift; omega)
  · simp

def terminalNat (s : Marked) : ℕ :=
  let k := s.base.lit
  let i := s.base.one
  let N := q-k-i
  ∑ m ∈ first d, ∑ r ∈ range (N+1),
    picks N (s.base.two+s.base.three) (s.two+s.three) r *
    ∑ n ∈ range (r+1), r.choose n *
    ∑ a ∈ range (i+1), picks i i s.one a *
    ∑ b ∈ range (r-n+a+1), (r-n+a).choose b *
      billNat P E u q d m k n b (r-n+a-b) (i-a)

theorem terminalNat_eq (s : Marked) (hq : q ≤ 28) (hs : s.base.lit+s.base.one ≤ q) :
    pairGroupedP roundedPrices q d (lanes P (2^500) u) (finalLane E (2^500)) s =
      (terminalNat P E u q d s : ℚ) / 2^1278 := by
  rw [grouped_eq _ _ _ _ _ hs]
  simp only [grouped,terminalNat,Nat.cast_sum,Nat.cast_mul,Finset.sum_div,mul_div_assoc]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r hr => ?_
  refine congrArg₂ (· * ·) rfl (Finset.sum_congr rfl ?_)
  intro n hn
  refine congrArg₂ (· * ·) rfl (Finset.sum_congr rfl ?_)
  intro a _
  refine congrArg₂ (· * ·) rfl (Finset.sum_congr rfl ?_)
  intro b _
  simp only [mem_range] at hr hn
  refine congrArg₂ (· * ·) rfl (billNat_eq P E u q d m _ n b _ _ hq ?_)
  omega

#print axioms aligned
#print axioms billNat_eq
#print axioms terminalNat_eq
end FoldFees
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
