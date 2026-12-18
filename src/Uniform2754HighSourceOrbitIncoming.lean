import Uniform2754HighSourceOrbitBank
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

variable {f : FrameOf} {k : Fin 3} {t : ℕ} (u : Joint.Query) (p : ℕ → ℚ)
    (C : Programs f k t u)
def dated (a d : ℕ) := ((u.total-a).descFactorial d : ℚ) / 2048^d

def disburse (x : Bucket 3) :=
  ∑ a ∈ range (u.total+1), p (a+u.extra) *
    ∑ d ∈ range (u.total-a+1),
      dated u a d *
        ∑ e ∈ Joint.terms.toFinset, fee u.floorAge (fun s => C a d s e) x

theorem balance : avg (disburse u p C) = incoming u p C := by
  unfold disburse incoming
  rw [avgFinite]
  apply sum_congr rfl
  intro a _
  rw [avgMultiple,avgFinite]
  apply congrArg (_ * ·)
  apply sum_congr rfl
  intro d _
  rw [avgMultiple,avgFinite]
  apply congrArg (dated u a d * ·)
  exact sum_congr rfl fun e he => feeAvg _ _ (List.mem_toFinset.mp he)

theorem datedNN (a d : ℕ) : 0 ≤ dated u a d := by unfold dated;positivity

theorem floorPay (pp : ∀ i,0≤p i) (x : Bucket 3) :
    0 ≤ disburse u p C x := by
  exact sum_nonneg fun a _ => mul_nonneg (pp _) (sum_nonneg fun d _ =>
    mul_nonneg (datedNN u a d) (sum_nonneg fun e _ => feeNN _ _ _))

theorem rowPay (pp : ∀ i,0≤p i) (x : Bucket 3) (a d : ℕ) (m : a+d ≤ u.total)
    (e : Weights) (he : e ∈ Joint.terms) (s : Shape) (hs : s=.full ∨ u.floorAge=0) :
    p (a+u.extra) * (dated u a d * payout (C a d s e) x) ≤ disburse u p C x := by
  unfold disburse
  refine le_trans ?_ (single_le_sum (fun j _ => mul_nonneg (pp _) (sum_nonneg fun i _ =>
    mul_nonneg (datedNN u j i) (sum_nonneg fun z _ => feeNN _ _ _))) (mem_range.mpr (by omega : a < u.total+1)))
  apply mul_le_mul_of_nonneg_left _ (pp _)
  refine le_trans ?_ (single_le_sum (fun i _ => mul_nonneg (datedNN u a i)
    (sum_nonneg fun z _ => feeNN _ _ _)) (mem_range.mpr (by omega : d < u.total-a+1)))
  apply mul_le_mul_of_nonneg_left _ (datedNN u a d)
  exact (feeBound u.floorAge (fun shape => C a d shape e) x hs).trans
    (single_le_sum (fun z _ => feeNN u.floorAge (fun shape => C a d shape z) x)
      (List.mem_toFinset.mpr he))
#print axioms balance
#print axioms rowPay
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
