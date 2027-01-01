import HeavyTail2752

/-! FinalDate2752. Both stop regimes expressed on the actual history
baskets, before any numerical comparison or clipping of profiles. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort
open Finset Contacts Batch
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open Uniform2754.HighSource.LateCount.Full
open Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

def historyCost {n : ℕ} (k : Fin 3) (p : Fin 44) (hn : 0 < n) : ℚ :=
  if 40 ≤ p.val then avg (Close.aggregate44 k p hn)
  else ∑ m : Fin 9, if m.val < 8 then avg (Fourth.aggregate40 k p m hn)
    else lastTail k p hn

theorem history_bound {n : ℕ} (k : Fin 3) (p : Fin 44) (hn : 0 < n) (lo : 36 ≤ p.val) :
    W k n * prob n (deepAt p.val k n) ≤ W k n * historyCost k p hn := by
  unfold historyCost
  split
  · next h => exact close_heavy k hn h
  · next h =>
    rw [late_exact _ _ _ lo,mul_sum,mul_sum]
    refine sum_le_sum fun m _ => ?_
    split
    · next hm => exact fourth_heavy k hn lo (by omega) m hm
    · next hm =>
      have e : m = 8 := Fin.ext (by change m.val = 8; omega)
      rw [e,show W k n = outerWeight k n * Load.unitCap k by
        unfold W outerWeight weightW; simp only [mul_assoc],mul_assoc (outerWeight k n) (Load.unitCap k)]
      exact mul_le_mul_of_nonneg_left (physical_tail k p hn lo) (outer_nn k n)

theorem final_of_history
    (cost : ∀ k : Fin 3, ∀ u : Fin 17, ∀ t : Fin 8,
      W k (u.val+29) * historyCost k ⟨t.val+36,by omega⟩
        (show 0 < u.val+29 by omega) ≤ dateCap k (u.val+29) (t.val+36)) :
    ∀ k i, i ∈ range 98 → live k i → i+1 < 46 →
      ∀ j ∈ Ico 36 44, W k (i+1) * prob (i+1) (deepAt j k (i+1)) ≤ dateCap k (i+1) j := by
  apply final_iff.mpr
  intro k u t
  rw [← late_exact _ _ _ (by omega)]
  exact (history_bound k ⟨t.val+36,by omega⟩ (show 0 < u.val+29 by omega)
    (by dsimp; omega)).trans (cost k u t)

#print axioms history_bound
#print axioms final_of_history
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort
