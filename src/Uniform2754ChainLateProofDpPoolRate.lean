import Uniform2754ChainLateProofDpPools
import Uniform2754ChainLateProofDpRates
import Uniform2754ChainLateProofDpPositive

/-! A bound for any subset of a pool, including the second draw of a pair. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
open Finset
variable {n j t a : ℕ} {coarse : Bool} {h : Hist} {S T E : Finset (Fin n)}
    {rate : ℕ → ℕ → Bool → ℚ}

def Fits (j t : ℕ) (coarse : Bool) (h : Hist) (a : ℕ) (S E : Finset (Fin n)) :=
  a = 1 → (S ∩ E).card ≤ staleCount n (resetBucket j t coarse h) ∧
    (t < startDate j → Disjoint S E)

theorem Fits.sub (fit : Fits j t coarse h a S E) (sub : T ⊆ S) : Fits j t coarse h a T E := by
  intro e
  obtain ⟨bound,off⟩ := fit e
  exact ⟨(card_le_card (inter_subset_inter sub Subset.rfl)).trans bound,
    fun early => (off early).mono_left sub⟩

def laneRate (rate : ℕ → ℕ → Bool → ℚ) (a : ℕ) (E : Finset (Fin n))
    (date dist : ℕ) (i : Fin n) := rate date dist (decide (a = 1 ∧ i ∉ E))

theorem cost_nn (hr : ∀ u d v, 0 ≤ rate u d v) (n j t : ℕ) (coarse : Bool)
    (h : Hist) (a date dist size : ℕ) :
    0 ≤ costAt n j t coarse rate h a date dist size := by
  unfold costAt
  dsimp only
  split
  · exact pooled_nn hr _ _ _ _ _ (hr _ _ _)
  · exact hr _ _ _

theorem Fits.sum (fit : Fits j t coarse h a S E)
    (mono : ∀ u d, rate u d true ≤ rate u d false) (date dist : ℕ) :
    (∑ i ∈ S, laneRate rate a E date dist i) ≤
      S.card * costAt n j t coarse rate h a date dist S.card := by
  by_cases e : a = 1
  · obtain ⟨bound,off⟩ := fit e
    let raw := rate date dist (decide (t < startDate j ∧ a = 1))
    have le : rate date dist true ≤ raw := by
      unfold raw
      cases decide (t < startDate j ∧ a = 1)
      · exact mono _ _
      · exact le_rfl
    unfold costAt
    dsimp only
    rw [if_pos e]
    refine le_trans ?_ (StopCover.pooled_sum rate _ _ _ S E bound le)
    apply sum_le_sum
    intro i hi
    by_cases m : i ∈ E
    · have late : ¬t < startDate j := fun early => disjoint_left.mp (off early) hi m
      simp [laneRate,m,late]
    · simp [laneRate,e,m]
  · simp [laneRate,costAt,e,sum_const,nsmul_eq_mul]

#print axioms Fits.sum
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
