import Uniform2754ChainLateProofDpDebit

/-! Charge the return factor at the restart where it is used. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
variable {n j : ℕ} {k : Fin 3} {p : Profile} {x : Ticket} {y : Bucket n} {z : Trace n j}
variable (k : Fin 3) (x : Ticket) (y : Bucket n) (z : Trace n j)

theorem debit_rank (hj : j < 44) (u : Ranks (Fin n)) {s : Finset (Fin n)}
    (h : realizes k (rerank k x u.2) (rerankBucket k y u) p z s)
    {i : Fin n} {t : ℕ} (m : startsAt z i t) (ht : t ≤ j) :
    debitAt k x y z t i =
      rawFactor k (rerank k x u.2) (rerankBucket k y u i) j (previous z i t) := by
  have bound := (previous_spec z i t).1
  rw [show rerankBucket k y u i = rerank k (y i) (fun c => u.1 c i) from rfl,
    swapFactor _ _ _ _ _ _ hj (by omega)]
  unfold debitAt debit
  by_cases pos : 0 < previous z i t
  · rw [if_pos ⟨m,pos⟩]
    have e : previous z i t - 1 + 1 = previous z i t := by omega
    have seen := (previous_spec z i t).2.1
    have lt := previous_before_end z i m
    have no : ¬selected k x y z i (previous z i t - 1) := by
      intro g
      have last := waive_last h (waive_swap hj u
        ((mem_filter.mp (cheapest_mem k x y z (previous z i t - 1))).2.2 i g))
      omega
    dsimp only
    rw [returnPart,if_pos (by omega),datedFee,if_pos ⟨by rwa [e],no⟩,e]
  · rw [if_neg (fun g => pos g.2),rawFactor,if_pos (.inl (by omega))]

#print axioms debit_rank
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
