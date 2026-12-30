import Uniform2752LargeSweepSlot

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
noncomputable section

variable {X : Type} [DecidableEq X]

theorem full_moment (ws : List ℚ) (z : ℚ) (k : ℕ) :
    ordinary 2048 ws z k = (z + 2048 * ws.sum)^k := by
  induction ws generalizing z with
  | nil => simp [ordinary,weighted]
  | cons w ws ih =>
    change (1-(2048:ℚ)/2048) * ordinary 2048 ws z k +
      (2048:ℚ)/2048 * ordinary 2048 ws (z+2048*w) k = _
    rw [ih,ih,List.sum_cons]
    norm_num
    rw [mul_add,add_assoc]

theorem full_power (S : Finset X) (w : X → ℚ) (k : ℕ) :
    ∑ U ∈ S.powerset, exactTerm w 2048 U k = (2048 * ∑ x ∈ S, w x)^k := by
  have h : (S.toList.map w).sum = ∑ x ∈ S, w x := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert x S hx ih =>
      rw [((toList_insert hx).map w).sum_eq,List.map_cons,List.sum_cons,ih,sum_insert hx]
  rw [exact_sum,full_moment,zero_add,h]

theorem short_events (S T : Finset X) (w : X → ℚ) (k : ℕ) :
    ∑ U ∈ T.powerset, shortCoeff S w k U = (2048 * ∑ x ∈ T ∩ S, w x)^k := by
  rw [← full_power]
  have cut : T.powerset.filter (fun U => U ⊆ S) = (T ∩ S).powerset := by
    ext U
    simp [subset_inter_iff]
  unfold shortCoeff
  rw [← sum_filter,cut]
variable {X : Type} [DecidableEq X] [Fintype X]

theorem large_events (B T : Finset X) :
    ∑ U ∈ T.powerset, largeCoeff B U = ((B ∩ T).card : ℚ) := by
  unfold largeCoeff
  rw [sum_comm]
  have cut : B ∩ T = B.filter (fun x => x ∈ T) := by ext; simp
  rw [cut,← sum_boole]
  exact sum_congr rfl fun x _ => by simp

theorem Markers.cover (s : Markers X) (c : ℚ) (d : ℕ) (T : Finset X)
    (hc : 0 < c) (hw : ∀ x, 0 ≤ s.weight x)
    (event : (s.big ∩ T).Nonempty ∨ c ≤ ∑ x ∈ T ∩ s.small, s.weight x) :
    1 ≤ ∑ U ∈ T.powerset, s.coeff c d U := by
  unfold coeff
  rw [sum_add_distrib,large_events,← sum_div,short_events]
  rcases event with hit | high
  · have many : 1 ≤ (s.big ∩ T).card := card_pos.mpr hit
    have pos : 0 ≤ ∑ x ∈ T ∩ s.small, s.weight x := sum_nonneg fun x _ => hw x
    exact le_add_of_le_of_nonneg (by exact_mod_cast many) (by positivity)
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [le_div_iff₀ (by positivity),one_mul]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left high (by norm_num)) _

#print axioms Markers.cover
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
