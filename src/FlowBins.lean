import PulseUnits
import FlowCanonical
namespace Short2755.Primary.Trio.Track.Block
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

theorem jumpSum {i : ℕ} (hi : i ≤ 255) :
    ∑ d ∈ range 54, jump (locate (i/255 : ℚ)) d = i/255 := by
  by_cases h : i = 0
  · subst i; norm_num [locate,jump]
  have m : 1/255 ≤ (i/255 : ℚ) := by
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h) (by norm_num)
  have n : (i/255 : ℚ) ≤ 1 := by
    rw [div_le_iff₀ (by norm_num : (0:ℚ)<255),one_mul]
    exact_mod_cast hi
  rw [locate,dif_pos ⟨m,n⟩]
  have u := bracketLimit m n
  have a : (bracket m n).j ∈ range 54 := mem_range.mpr (by omega)
  have b : (bracket m n).j+1 ∈ range 54 := mem_range.mpr (by omega)
  simp only [jump,sum_add_distrib,sum_ite_eq',a,b,if_true]
  exact bracketVal m n

variable (t : Fin 14)
def countRank (v : Vec) := (accepted (slotAt t) v).card

theorem countBound (v : Vec) : countRank t v ≤ 255 := by
  apply (card_le_univ _).trans
  simp [Word]

def rankBuckets (F : Vec → ℚ) (i : ℕ) :=
  ∑ v ∈ rowBox t, if countRank t v = i then F v else 0

theorem regroupBins (F : Vec → ℚ) (g : ℕ → ℚ) :
    ∑ v ∈ rowBox t, F v * g (countRank t v) =
    ∑ i ∈ range 256, rankBuckets t F i * g i := by
  simp only [rankBuckets,sum_mul,ite_mul,zero_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro v _
  have h : countRank t v ∈ range 256 := mem_range.mpr (Nat.lt_succ_of_le (countBound t v))
  simp [h]

variable (seven : Bool) (k r n : ℕ)
def rawBins := rankBuckets t (differenceAt (rawCDF seven t k r n))
theorem binnedEdge (q d : ℕ) (m : k+r≤q) :
    (pulseKernel q seven).edge t k r n d =
    (∑ i ∈ range 256, rawBins t seven k r n i * jump (locate (i/255:ℚ)) d) / normalizer t k r := by
  rw [normalizedEdge _ _ _ _ _ _ _ m]
  exact congrArg (fun x => x / normalizer t k r)
    (regroupBins t _ (fun i => jump (locate (i/255:ℚ)) d))

theorem binnedTotal (q : ℕ) (m : k+r≤q) :
    (∑ d ∈ range 54, (pulseKernel q seven).edge t k r n d) =
      (∑ i ∈ range 256, rawBins t seven k r n i * (i/255:ℚ)) / normalizer t k r := by
  simp_rw [binnedEdge t seven k r n q _ m]
  rw [←sum_div,sum_comm]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [←mul_sum,jumpSum (Nat.le_of_lt_succ (mem_range.mp hi))]

#print axioms binnedTotal
end
end Short2755.Primary.Trio.Track.Block
