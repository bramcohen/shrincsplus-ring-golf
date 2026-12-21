import Uniform2754HighSourceOrderedEventOrdForestCoord
import Uniform2754HighSourceOrderedEventOrdForestTable

/-! All nonroot continuation costs are at most one, including the
partner case where the bump is present in the table entry. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early
open Finset ForestMass
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000

variable {q : ℚ} {r F a b : ℕ → ℚ} {R : ℕ → Finset Site} {N : ℕ}

theorem bearing_upper (hr : RatesOK q r F) (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t)
    (hend : ∀ t, N ≤ t → R t = ∅) (t : ℕ) (x : Site) :
    bearing q r F R b (table q r F R a b N) t x ≤ 1 := by
  have hp : 0 ≤ (pp q r F t : ℝ) := by
    unfold pp
    exact_mod_cast ppq_nonneg hr t
  have hu : (pp q r F t : ℝ) ≤ 1 := by
    suffices pp q r F t ≤ 1 by exact_mod_cast this
    unfold pp
    have hpos : 0 < q * r t + F (t+1) := lt_of_le_of_ne (hr.hκ0 t) (hr.hκ t).symm
    rw [div_le_one hpos]
    linarith [hr.hw t]
  have hv := table_nonneg (roots:=R) hr ha hb N (t+1) x
  unfold bearing
  split
  · exact zero_le_one
  rename_i hx
  rw [div_le_one (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hp hv))]
  by_cases ht : t+1 < N
  · rw [table_step ht, entry, if_neg hx]
    by_cases h : rootPartner (R (t+1)) x
    · rw [if_pos h, bumpS]
      unfold rootPartner at h
      rw [if_pos h, Rat.cast_add, Rat.cast_one, mul_assoc]
      exact le_add_of_nonneg_left zero_le_one
    · rw [if_neg h, bumpS]
      unfold rootPartner at h
      rw [if_neg h, Rat.cast_one, mul_one]
      linarith
  · have he (s : ℕ) (hs : N ≤ s) (c : Site) : table q r F R a b N s c = 0 := by
      simp [table, Nat.sub_eq_zero_of_le hs, ForestMass.replay]
    simpa [childProd, he _ (show N ≤ t+1+1 by omega), he _ (show N ≤ t+1 by omega),
      hend _ (show N ≤ t+1 by omega), bumpS] using hu

theorem full_bearing_upper (hr : RatesOK q r F) (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t)
    (path : ℕ → Site) (bit : ℕ → Bool) (t : ℕ) (x : Site) :
    bearing q r F (fullRoots path bit) b (table q r F (fullRoots path bit) a b 46) t x ≤ 1 :=
  bearing_upper hr ha hb (fun j hj => by simp [fullRoots,show ¬j ≤ 45 by omega]) t x

#print axioms full_bearing_upper
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early
