import Uniform2754ChainLateProofTraceServe
import Uniform2754ChainLateProofTraceMasks

/-! Rank tests used by the census. Keep individual fresh passes, test
a retained group only up to size three, and drop larger group tests. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
variable {n j : ℕ} {k : Fin 3} {x : Ticket} {y : Bucket n} {a : Schedule n j}
    {r : Fin n → ℕ}

def smallGroup (G : Finset (Fin n)) := if G.card ≤ 3 then G else ∅

def eligibility (k : Fin 3) (x : Ticket) (y : Bucket n) (a : Schedule n j) (t : ℕ) :=
  if ht : t < j then
    if needCenter k x y a ⟨t,ht⟩ then smallGroup (retained k x y a t)
    else (fresh k x y a t).filter fun i => a ⟨t,ht⟩ = .inl (i,false)
  else if t = j then smallGroup (retained k x y a j) else ∅

theorem eligibility_checks (plan : admissibleStops k x y a r) :
    checks (eligibility k x y a) j (oldRanks k x y) := by
  constructor
  · intro t ht
    unfold passes
    rw [eligibility,dif_pos ht]
    split
    next need =>
      have h := centerPass plan ⟨t,ht⟩ need
      unfold smallGroup
      split
      · exact fun _ => h
      · simp
    next =>
      rintro ⟨i,hi⟩
      have obs := plan.1 ⟨t,ht⟩
      rw [(mem_filter.mp hi).2,positiveAt] at obs
      exact ⟨i,hi,obs.2 rfl⟩
  · rintro ⟨i,hi,h⟩
    rw [eligibility,dif_neg (lt_irrefl j),if_pos rfl,smallGroup] at hi
    split at hi
    · exact (not_le_of_gt (finalCenter plan hi).2) h
    · exact notMem_empty _ hi

#print axioms eligibility_checks
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
