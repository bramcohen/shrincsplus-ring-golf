import Uniform2754OrderedGapCost
import Uniform2754OrderedBeforePaid

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open Finset Contacts Cover Batch Direct
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 24000

def smallGap (k : Fin 3) (n j : ℕ) :=
  commonPrice k n * ∑ i : Fin 57, occurrenceCost (lengthEvent j ⟨i.val,by omega⟩) k n

def EarlyGap (G : Fin 3 → ℕ → ℕ) : Prop :=
  ∀ k n, 29 ≤ n → n ≤ 73 → Active k n →
    (∑ j : Fin 44, if j.val < 26 then
      smallGap k n j.val + (dateTicks k n j.val : ℚ)/2^20 else 0) ≤ (G k n : ℚ)/2^20

theorem EarlyGap.paid {G : Fin 3 → ℕ → ℕ} (gap : EarlyGap G) : BeforePaid G := by
  intro k i hi a
  have lo := a.1
  have h : i+1 ≤ 73 := activeRange k ⟨i,hi⟩ a
  refine le_trans ?_ (add_le_add le_rfl (gap k _ lo h a))
  rw [HighSource.weighted,if_pos a,HighSource.before,mul_sum,fullPrice,←sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  by_cases y : j.val < 26
  · simp only [if_pos y]
    rw [Return.OrbitBill.exactClasses k (i+1) j.val 11 le_rfl,mul_add,add_assoc,
      add_comm (1/2^20 : ℚ)]
    exact add_le_add_right (gapPrice58 a lo h y) _
  simp only [if_neg y,mul_zero,add_zero,le_refl]

#print axioms EarlyGap.paid
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
