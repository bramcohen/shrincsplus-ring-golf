import Uniform2754ChainRepairBulkInt
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins

namespace Integers
open Paths _root_.Alias29 _root_.Alias29.CDF

open Fees Visits

def tab (n : ℕ) (j : Fin 11) (q z : ℕ) (X : Sheet) : Profile :=
  fun N k d =>
    let a := k+d
    let s := 4*j.val
    if a<9 then small j q z X N k d
    else 6^d * ceilQ (large n s q z X a (N-a)) (denom s (high n a))

theorem loads (n : ℕ) (j : Fin 11) (q z N k d : ℕ) (X : Sheet) :
    capped (coupon n (4*j.val) q z X) (4*j.val) 9 (paid (small j q z X)) N k d ≤
      paid (tab n j q z X) N k d := by
  simp only [capped,paid,tab]
  split
  · exact le_rfl
  rw [largeEq]
  have e := upperScaled (large n (4*j.val) q z X (k+d) (N-(k+d)))
    _ (denomPos (4*j.val) (high n (k+d)))
  refine le_trans (mul_le_mul_of_nonneg_left e (show (0:ℚ)≤6^d by positivity)) ?_
  simp [norm,mul_div_assoc]

theorem regular (n extent : ℕ) (widen : n ≤ extent) (j : Fin 11) (mid : j.val=7 ∨ j.val=8)
    (q z : ℕ) (X Y : Sheet) (keys : ∀ k d,k+d<9 → gridOK (mode j 5 (k+d)) k d)
    (good : ∀ k h,k+h≤extent → total (tab extent j q z X) k h≤Y k h) :
    ∃ P G,BlockBook q z n (4*j.val) (cash X) (cash Y) P G := by
  refine ⟨_,_,Fees.booked j mid 5 9 (by decide) q z (cash X) (cash Y) _
    (coupon extent (4*j.val) q z X) (paid (small j q z X))
    (nn _) (simpleValid n (4*j.val) q z) ?_ ?_ ?_⟩
  · intro N _ k d _ w
    exact smallGood j q z N k d X (keys k d w)
  · intro a y _
    exact couponOK _ _ _ _ _ _ (le_trans y widen)
  intro N w k h
  refine le_trans ?_ (accepts extent _ _ good N (le_trans w widen) k h)
  apply sum_le_sum
  exact fun d _ => mul_le_mul_of_nonneg_left (loads extent j q z N k d X) (Nat.cast_nonneg _)

theorem regularCompute (n : ℕ) (j : Fin 11) (mid : j.val=7 ∨ j.val=8)
    (q z : ℕ) (X : Sheet) (keys : ∀ k d,k+d<9 → gridOK (mode j 5 (k+d)) k d) :
    ∃ P G,BlockBook q z n (4*j.val) (cash X) (cash (total (tab n j q z X))) P G :=
  regular n n le_rfl j mid q z X _ keys (fun _ _ _ => le_rfl)
#print axioms regularCompute

end Integers
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

