import TrioInvariant
import TrioExchange
import TrioBooked
namespace Short2755.Primary.TrioCross
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio (Phys liftPath dest)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
variable (i : Fin 31) (p : Phys) (B : Helpers i) (R : Matrix (load i))
theorem countHits : Trio.number i B R p = (hits i p B).card := by
  unfold Trio.number
  rw [Rank.stable]
  unfold occupancy count Active
  rw [Fintype.card_subtype]
  rfl

theorem matchCounts (E : Mask i) (he : E ⊆ contacts i p B) :
    Trio.number i (assign i p B E) R p = E.card ∧
    Trio.number i (assign i p B E) R (mate p) = (contacts i p B).card - E.card := by
  rw [countHits,countHits,assigned i p B E he]
  have h := stay i p B E
  unfold contacts at h ⊢
  rw [←h,card_union_of_disjoint (disjointHits i p _),assigned i p B E he]
  omega
theorem fixedScore (E : Mask i) : joined i (assign i p B E) R p = joined i B R p := by
  symm
  apply joinMove
  intro j
  unfold assign
  split <;> simp

def pairCost := coin (contacts i p B).card (paired (joined i B R p))
theorem subsetCost (hn : load i ≤ 18) :
    (∑ F ∈ (contacts i p B).powerset, single i (assign i p B F) R p (mate p)) /
      2^(contacts i p B).card ≤ pairCost i p B R := by
  have hh := (contacts i p B).card_le_univ
  rw [Fintype.card_fin] at hh
  have hz : 0 ≤ joined i B R p := by
    unfold joined
    exact mul_nonneg (div_nonneg (ActiveCert.positive i) (by positivity))
      (prod_nonneg fun _ _ => umean_nonneg fun _ => by split <;> norm_num)
  refine le_trans ?_ (groupedBound hz (contacts i p B).card (hh.trans hn))
  rw [coinMean]
  unfold coin
  simp only [←nsmul_eq_mul]
  rw [←sum_powerset_apply_card (x:=contacts i p B)
    (fun n => feeProduct (joined i B R p) n ((contacts i p B).card-n))]
  apply le_of_eq
  congr 1
  apply sum_congr rfl
  intro E he
  obtain ⟨h1,h2⟩ := matchCounts i p B R E (mem_powerset.mp he)
  rw [splitTerm i _ R _ _ (sibling i p),h1,h2,fixedScore]

theorem maskAverage (hn : load i ≤ 18) :
    umean (Helpers i) (fun D => single i D R p (mate p)) ≤
    umean (Helpers i) (fun D => pairCost i p D R) := by
  rw [fair i p]
  exact umean_mono fun D => subsetCost i p D R hn

def targetSum (B : Helpers i) (R : Matrix (load i)) := ∑ x, pairCost i x B R
theorem directBudget (hn : load i ≤ 18) : amount i (siblings i) ≤ amount i (targetSum i) := by
  unfold amount siblings targetSum
  apply mul_le_mul_of_nonneg_left _ (Cells.nonneg _ _)
  simp_rw [umean_sum]
  apply sum_le_sum
  intro x _
  rw [commute (fun b r => single i b r x (mate x)),commute (fun b r => pairCost i x b r)]
  exact umean_mono fun r => maskAverage i x r hn
#print axioms directBudget
end
end Short2755.Primary.TrioCross
