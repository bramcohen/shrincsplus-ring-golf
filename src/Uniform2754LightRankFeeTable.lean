import Uniform2754LightFeeTable

/-! UNTESTED. Certify the high-rank contribution once for all cold gaps.
Apply the rounding tick to the combined bound, never to individual ranks. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
open Reuse WideFinal
noncomputable section
set_option maxHeartbeats 2600000

abbrev RankTailTable := Fin 4 → Finset (Fin 4) → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ

def rankFeeTable (R q : ℕ) (lo : ℕ → FeeTable) (hi : RankTailTable) : FeeTable :=
  fun d m b s p y D gap =>
    let v := (∑ c ∈ range (min 6 (s+p+1)), lo c d m b s p y D gap) + hi d m b s p y D
    v * R + if v = 0 then 0 else feeDen q

private theorem tick_mono (R q u v : ℕ) (h : u ≤ v) :
    u * R + (if u = 0 then 0 else feeDen q) ≤
      v * R + (if v = 0 then 0 else feeDen q) := by
  refine Nat.add_le_add (Nat.mul_le_mul_right R h) ?_
  by_cases hu : u = 0
  · rw [if_pos hu]
    exact Nat.zero_le _
  · simp only [if_neg hu, if_neg (show v ≠ 0 by omega), le_refl]

theorem feeTableBound_of_ranks (R q : ℕ) (inc : Bool) (lo : ℕ → FeeTable) (hi : RankTailTable)
    (low : ∀ (d : Fin 4) (m : Finset (Fin 4)), d ∈ m → ∀ b s, s+b ≤ q →
      ∀ p y D gap, p ≤ 25 → y ≤ p → gap+p+D ≤ b → ∀ c < min 6 (s+p+1),
        coreRow (Partial.due inc d m).card q d m b s p D gap c
          (fun v => directRank (2^500) s v p y c) ≤ lo c d m b s p y D gap)
    (high : ∀ (d : Fin 4) (m : Finset (Fin 4)), d ∈ m → ∀ b s, s+b ≤ q →
      ∀ p y D, p ≤ 25 → y ≤ p → p+D ≤ b →
        highRow (Partial.due inc d m).card q d m b s p D
          (fun v => ∑ c ∈ Ico 6 (s+p+1), directRank (2^500) s v p y c) ≤ hi d m b s p y D) :
    FeeTableBound R q inc (rankFeeTable R q lo hi) := by
  intro d m hd b s hs p y D gap hp hy fit
  unfold coreFee rankFeeTable
  refine tick_mono R q _ _ ?_
  rw [coreBase_split]
  refine Nat.add_le_add (sum_le_sum ?_) (high d m hd b s hs p y D hp hy (by omega))
  intro c hc
  exact low d m hd b s hs p y D gap hp hy fit c (mem_range.mp hc)

#print axioms feeTableBound_of_ranks
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
