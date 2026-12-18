import SmallFinish
namespace Short2755.Primary.RootGame.CellChoice
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset FitsCert
open Grid.Join.CoverageSplit.RootInactive (both pooled)
open Grid.Join.CoverageSplit.RootInput.Offer (Frozen)
open _root_.Short2755.Primary.Grid.Join.Measure
open AllRows Trio.Track.Both Trio.Track
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 10000

open Reserve

theorem allAt (q : ℕ) (p : ℚ)
    (z : Row → ℚ) (pos : ∀ w ∈ tightTable, 0 ≤ z w)
    (hm : envelope z ≤ 1) (hp : both tightG price + z tightG ≤ Small.budget)
    (prices : ∀ w ∈ tightTable, both w price + z w ≤ Reserve.budget w)
    (game : ∀ w ∈ tightTable, (w.lo ≤ q ∨ (w = tightG ∧ 380688 ≤ q)) →
      q ≤ w.hi → represented q p z w)
    (zero : q < 380688 → p = 0) (one : p ≤ 1) :
    p ≤ q * (1/2^127) := by
  by_cases lo : q < 380688
  · rw [zero lo]
    positivity
  by_cases hi : 2^127 ≤ q
  · apply one.trans
    rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast hi
  by_cases mid : q < 761376
  · have hw : tightG ∈ tightTable := by simp [tightTable]
    have low := Nat.le_of_not_lt lo
    have high : q ≤ Small.first.hi := Nat.le_of_lt_succ mid
    exact smallFinish q low mid p z (pos _ hw) hm hp
      (game _ hw (.inr ⟨rfl,low⟩) (high.trans Small.windowOK.2.2))
  have rate : targetRate/2^127 ≤ (1:ℚ)/2^127 := by decide +kernel
  refine le_trans (pricedFinish q (Nat.le_of_not_lt mid) ((Nat.lt_of_not_ge hi).le) p z pos hm
    prices ?_) (mul_le_mul_of_nonneg_left rate (by positivity))
  intro w hw l h
  obtain ⟨K,I,fk,fi,ν,bad,F,o,a,π,other,b,m,r,_⟩ := game w hw (.inl l) h
  exact ⟨K,I,fk,fi,ν,bad,F,o,a,π,other,b,m,r⟩

theorem allBudgets (q : ℕ) (p : ℚ)
    (z : Row → ℚ) (pos : ∀ w ∈ tightTable, 0 ≤ z w)
    (hz : compatible z) (hm : envelope z ≤ 1)
    (out : outside range13 z ≤ restCap)
    (hp : amount48 z ≤ Small.budget)
    (tilt : amount48 z + trade*(tenPrice z-sideCap) ≤ Reserve.pool)
    (game : ∀ w ∈ tightTable, (w.lo ≤ q ∨ (w = tightG ∧ 380688 ≤ q)) →
      q ≤ w.hi → represented q p z w)
    (zero : q < 380688 → p = 0) (one : p ≤ 1) :
    p ≤ q * (1/2^127) := by
  have total := (edgeWhole z).trans (ledger48 z)
  have tilt' := (add_le_add total (mul_le_mul_of_nonneg_left
    (sub_le_sub_right (tenBound z) sideCap) (by norm_num [trade] : 0 ≤ trade))).trans tilt
  exact allAt q p z pos hm (total.trans hp)
    (Reserve.allPrices z hz (total.trans (hp.trans (by decide +kernel))) out tilt') game zero one

#print axioms allBudgets
end
end Short2755.Primary.RootGame.CellChoice
