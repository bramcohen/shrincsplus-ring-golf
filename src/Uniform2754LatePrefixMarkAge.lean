import Uniform2754LatePrefixReuse
import Uniform2754LatePrefixRankAdvance

/-! Every nonzero mask belongs to a lane observed in the current block.
This connects the release date comparison to the absence of a prior mark. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix
variable {y : Fin n → Ticket} {tr : Trace n j} {t : ℕ} {i : Fin n}

theorem test_observed (h : i ∈ (calendar k x y tr).helpers t) :
    i ∈ touched k x y tr t := by
  simp only [calendar] at h
  split at h
  · exact mem_union.mpr (.inl (mem_union.mpr (.inl h)))
  · have e := (mem_filter.mp h).2
    unfold sends atTime at e
    split at e
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _,_,false,rfl,e⟩))
    · contradiction

def MarkAge (t : ℕ) (d μ : Fin n → ℕ) :=
  ∀ i, μ i ≠ 0 → t/4*4 < d i

theorem MarkAge.advance {μ : Fin n → ℕ} {r : Row}
    (h : MarkAge t (observed k x y tr t) μ) :
    MarkAge (t+1) (observed k x y tr (t+1))
      (advanceMask r t ((calendar k x y tr).helpers t) μ) := by
  intro i nz
  unfold advanceMask at nz
  split at nz
  · exact (nz rfl).elim
  · rename_i no
    simp only [closing,Bool.or_eq_true,beq_iff_eq] at no
    rw [observed_next,observedAt]
    split
    · omega
    · rename_i off
      have miss : i ∉ (calendar k x y tr).helpers t := fun e => off (test_observed e)
      rw [groupMask,if_neg miss] at nz
      have := h i nz
      omega

theorem Legal.clear (h : Legal k x y tr) {μ : Fin n → ℕ}
    (age : MarkAge t (observed k x y tr t) μ) (use : i ∈ newUses tr t)
    {H : Ticket → Prop} {fee : ℕ} (d : Dormant k x j H (observed k x y tr t i) fee)
    (hy : H (y i)) : μ i = 0 := by
  by_contra nz
  have gt := age i nz
  have le : observed k x y tr t i ≤ t := (lastObs_bound _ _ _).1
  exact gt.not_ge (h.reuse use d hy le (by omega)).2

#print axioms Legal.clear
#print axioms MarkAge.advance
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
