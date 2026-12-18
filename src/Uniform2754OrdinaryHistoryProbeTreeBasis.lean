import Uniform2754OrdinaryHistoryProbeTreeTouch
import Mathlib.Algebra.Group.ForwardDiff
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Tree

def changeBasis (a : ℚ) (r k : ℕ) :=
  (-1:ℚ)^r * ((fwdDiff (1:ℚ))^[k] (fun x : ℚ => x^r)) (-a)

theorem truncated (a : ℚ) (m r : ℕ) :
    (a-m)^r = ∑ k ∈ range (r+1),(m.choose k:ℚ) * changeBasis a r k := by
  have g : (a-m)^r = ∑ k ∈ range (m+1),(m.choose k:ℚ) * changeBasis a r k := by
    rw [show a-(m:ℚ) = (-1) * (-a + m • (1:ℚ)) by rw [nsmul_eq_mul];ring,mul_pow]
    have h := shift_eq_sum_fwdDiff_iter (1:ℚ) (fun x : ℚ => x^r) m (-a)
    rw [h,mul_sum]
    apply sum_congr rfl
    intro k _
    rw [nsmul_eq_mul,changeBasis]
    ring
  rw [g]
  rcases le_total m r with e|e
  · apply sum_subset (range_mono (Nat.add_le_add_right e _))
    intro k _ h
    rw [Nat.choose_eq_zero_of_lt (by rw [mem_range] at h;omega : m<k)]
    simp
  symm
  apply sum_subset (range_mono (Nat.add_le_add_right e _))
  intro k _ h
  rw [mem_range] at h
  simp [changeBasis,fwdDiff_iter_pow_eq_zero_of_lt (by omega : r<k)]

theorem basisValue (a : ℚ) (r k : ℕ) :
    changeBasis a r k =
    ∑ i ∈ range (k+1),(-1:ℚ)^(k-i) * (k.choose i:ℚ) * (a-i)^r := by
  rw [changeBasis,fwdDiff_iter_eq_sum_shift,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [zsmul_eq_mul,nsmul_eq_mul,show a-(i:ℚ) = -1 * (-a+i*1) by ring,mul_pow]
  push_cast
  ring
#print axioms truncated
#print axioms basisValue
end Seam.Tree
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
