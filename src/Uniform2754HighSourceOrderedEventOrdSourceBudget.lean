import Uniform2754HighSourceOrderedEventOrdSourceHits

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

theorem disjoint_hits (v x n : ℕ) :
    Disjoint (hits v x n false) (hits v x n true) := by
  apply Finset.disjoint_left.mpr
  intro i ha hb
  simp only [hits,mem_filter,mem_range] at ha hb
  have h := Nat.ModEq.add_left_cancel' (v/2) (ha.2.symm.trans hb.2)
  simp only [Nat.ModEq,targetDelta,Bool.false_eq_true,if_false,if_true] at h
  omega

theorem hits_budget (v x n : ℕ) :
    (hits v x n false).card + (hits v x n true).card ≤ n := by
  rw [←card_union_of_disjoint (disjoint_hits v x n)]
  exact (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans_eq
    (card_range n)

def likelihood (v x k : ℕ) (arrive : Bool) :=
  ((hits v x (2^k) arrive).card : ℚ) / 2^(k+arrive.toNat)

theorem budget (v x k : ℕ) : likelihood v x k false + likelihood v x k true ≤ 1 := by
  have h := hits_budget v x (2^k)
  have hq : ((hits v x (2^k) false).card : ℚ) + (hits v x (2^k) true).card ≤ (2:ℚ)^k :=
    by exact_mod_cast h
  simp only [likelihood,Bool.toNat_false,Bool.toNat_true,Nat.add_zero,pow_succ]
  field_simp
  linarith [show (0:ℚ) ≤ (hits v x (2^k) true).card by positivity]

#print axioms budget
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
