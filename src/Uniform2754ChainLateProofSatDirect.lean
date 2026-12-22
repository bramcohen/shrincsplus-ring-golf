import Uniform2754ChainLateProofSatRoots
import Uniform2754ChainLateProofSatBill
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 14000
namespace Census

open Reentry.Uniform2754.HighSource
open Reentry.Paired Reentry.Paired.Forest
open Reentry.Paired.Forest.Single
open Reentry.Paired.Forest.Single.Prefix
open Mixed.Coarse Mixed Mixed.Packed Mixed.Ending Mixed.Kernel

variable {b : Fin 11} {c : ℕ} {p : Fin 44} {k : Fin 3} {i : Fin 28}

theorem satDirect (k : Fin 3) (i : Fin 28) (A : ℕ → Deck) (I : ℕ → Sat.Page)
    (ok : ∀ b, b ≤ 10 → Agrees (A b) 28 (Event.width k) b)
    (inv : Sat.Invoices (i.val+1) (satSheet (Event.width k) (i.val+1)) I)
    (amount : ℕ) (fits : Sat.result (Event.width k) (i.val+1) A I ≤ amount) :
    (∑ p : Fin 44, if 32 ≤ p.val then Late.direct p k i else 0) ≤
      Late.scale k i * (Load.unitCap k *
        ((amount:ℚ) / ((Event.width k:ℚ)^(i.val+1) * satUnit (i.val+1)))) := by
  have charge : (∑ p ∈ Sat.dates 0, satAmount k i p) ≤ amount :=
    (Sat.roots (widthOK k) (by omega : i.val+1 ≤ 28) A (sourceDeck (i.val+1) (Event.width k))
      ok (fun a _ => sourceOK _ _ a) inv).trans fits
  have vals : (∑ p ∈ Sat.dates 0, (satAmount k i p:ℚ)) ≤ (amount:ℚ) := by exact_mod_cast charge
  rw [←sum_filter]
  have dates : (univ.filter fun p : Fin 44 => 32 ≤ p.val) = Sat.dates 0 := by simp [Sat.dates]
  rw [dates]
  refine le_trans (sum_le_sum (fun p hp => satPrice k i p (mem_filter.mp hp).2.1)) ?_
  rw [←mul_sum,←mul_sum,←sum_div]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right vals (by positivity)) ?_) ?_
  · exact Load.capPos _
  unfold Late.scale Load.commonPrice Load.common
  positivity

#print axioms satDirect
end Census
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
