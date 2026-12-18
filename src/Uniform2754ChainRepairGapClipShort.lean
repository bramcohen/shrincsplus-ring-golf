import Uniform2754ChainRepairGapClipBypass
import Uniform2754ChainRepairGapClipStripe
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

namespace Single
variable {n u c : ℕ} {g : Fin n → Status} {p : Pick (Fin n)}

theorem extraShort (b : Fin 11) (hc : c<4) (i : Bool) (V : ℕ → ℚ)
    (h : weight g u b.val p ≠ 0) (r : Restrict b.val g) (hn : ∀ a,0 ≤ V a)
    (lo : 0<load p false+load p true) (hi : load p false+load p true ≤ 73) :
    shortCell u n b c (atAge b.val g 0).card i V (load p false) (load p true) ≤
      16^(load p false + load p true) *
        V ((atAge b.val g 0).card + load p false + load p true) := by
  rw [shortCell,countsLoad]
  let v := V ((atAge b.val g 0).card + load p false + load p true)
  have pos : 0 ≤ v := hn _
  rw [mul_comm (16^_),←avgConst (A:=Bits 4) (v * 16^(load p false + load p true))]
  apply avgMono
  intro f
  have cost :
      (∑ d : Mask,v*((slotMass (load p false) (load p true) (needMask i d):ℚ)/4)) ≤
        v*16^(load p false+load p true) := by
    rw [←mul_sum,←sum_div,←Nat.cast_sum]
    refine mul_le_mul_of_nonneg_left ((div_le_iff₀ (by norm_num : (0:ℚ)<4)).mpr ?_) pos
    rw [mul_comm]
    exact_mod_cast grant _ _ i lo hi
  refine le_trans (sum_le_sum ?_) cost
  intro d _
  rw [Masks.ind]
  split
  · rw [one_mul]
    exact (bypass c (stencil b.val f) d (needMask i d) V h r hn).trans
      (mul_le_mul_of_nonneg_left (tallyBound hc _) pos)
  rw [zero_mul]
  positivity
#print axioms extraShort
end Single
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
