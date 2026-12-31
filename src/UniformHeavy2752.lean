import Uniform2752LargeRetained

/-! A summed heavy budget, with a specialization to the unsplit 51 rows.
The physical probability bounds remain hypotheses. -/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort
open Finset Contacts Paths Batch MiddleBand
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

theorem heavy_from_totals (s e m d : ℚ)
    (hs : (∑ k : Fin 3, above (fun w q => W w q * unionProb w q) k) ≤ s)
    (he : below (fun k q => W k q * mass (range 26) k q) ≤ e)
    (hm : below (fun k q => W k q * mass (Ico 26 36) k q) ≤ m)
    (hd : below (fun k q => W k q * mass (Ico 36 44) k q) ≤ d)
    (budget : s + e + m + d ≤ 643693341) :
    10^6 * largeBill coreHeavy ≤ 71358/100 := by
  have hz (k : Fin 3) (q : ℕ) : prob q (fun a r => ¬ keepAll k q a r) = 0 := by
    simp [keepAll, prob, avg, Masks.ind]
  have deep : 10^6 * largeBill (during deepRate) ≤ (s + e + m + d) / 2^20 := by
    refine large_rows keepAll s e m d hs ?_ ?_ hd
    · simp only [hz, zero_add]
      simp only [keepAll, and_true]
      exact he
    · simp only [keepAll, and_true]
      exact hm
  rw [coreSplit, mul_add]
  linarith only [HeavyBillParts.both_le, deep, budget]

theorem heavy_from_original (s d : ℚ)
    (hs : (∑ k : Fin 3, above (fun w q => W w q * unionProb w q) k) ≤ s)
    (first : ∀ k i, i ∈ range 98 → live k i → i+1 < 46 →
      W k (i+1) * ((∑ j ∈ range 26, prob (i+1) (fun a r =>
        deepAt j k (i+1) a r ∧ allowed (physical k (i+1)) a r)) +
          spillS (Event.width k) (i+1)) ≤ (firstOriginal k (i+1) : ℚ))
    (middle : ∀ k i, i ∈ range 98 → live k i → i+1 < 46 →
      W k (i+1) * (∑ j ∈ Ico 26 36, prob (i+1) (fun a r =>
        deepAt j k (i+1) a r ∧ allowed (physical k (i+1)) a r)) ≤
          (middleOriginal k (i+1) : ℚ))
    (hd : below (fun k q => W k q * mass (Ico 36 44) k q) ≤ d)
    (budget : s + d ≤ 243893074) :
    10^6 * largeBill coreHeavy ≤ 71358/100 := by
  refine heavy_from_totals s 390492639 (9286386 + 21242) d hs ?_ ?_ hd (by linarith only [budget])
  · refine le_trans (below_mono ?_) firstOriginal_sum
    intro k i hi hl hq
    exact early_unrestricted k (i+1) (W_nonneg k (i+1)) (first k i hi hl hq)
  · have total := add_le_add middleOriginal_sum spillTotal
    rw [← below_add] at total
    refine le_trans (below_mono ?_) total
    intro k i hi hl hq
    exact unrestricted (physical_counts k (i+1)) (W_nonneg k (i+1)) (middle k i hi hl hq)

#print axioms heavy_from_totals
#print axioms heavy_from_original
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort
