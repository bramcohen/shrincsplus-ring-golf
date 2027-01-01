import HeavyInventory2752
import Uniform2754ChainLateProofSnapshot
import HeavyAges2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.LateCount.Full
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

variable {n j : ℕ} {k : Fin 3} {x : Ticket} {v : Population k n j x}

theorem selected_price (a : Snapshot v) (lo : 36 ≤ j) (hi : j < 44)
    (s m d : ℕ) :
    orderedCost univ (fun i => (Census.actualEntry s m v i).selected) d ≤
      (leave v a.keep).cost * a.profile.coeff n d := by
  let r := leave v a.keep
  obtain ⟨e,h⟩ := a.rates
  rw [← a.profile.permuted e]
  let u := fun i => a.profile.rate (e i).val / 2048
  have un (i : Fin n) : 0 ≤ u i := by
    unfold u Profile.rate
    split_ifs <;> positivity
  have fnn (i : Fin n) : 0 ≤ r.fee i := zero_le_one.trans (r.one i)
  have le (i : Fin n) : v.unit i ≤ r.fee i * u i := by
    have g := (div_le_iff₀ (zero_lt_one.trans_le (r.one i))).mp (h i)
    unfold Population.unit u
    rw [scale_one k j lo hi]
    refine (mul_le_mul_of_nonneg_right g (by norm_num : 0 ≤ (1:ℚ)/2048)).trans_eq ?_
    ring
  change _ ≤ r.cost * orderedCost univ u d
  unfold orderedCost subsetCost
  rw [mul_left_comm r.cost]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_sum]
  refine sum_le_sum fun t _ => ?_
  have select (i : Fin n) :
      0 ≤ (Census.actualEntry s m v i).selected ∧
      (Census.actualEntry s m v i).selected ≤ v.unit i := by
    change 0 ≤ (if i ∈ active v s m then v.unit i else 0) ∧
      (if i ∈ active v s m then v.unit i else 0) ≤ v.unit i
    split <;> simp [v.rateNN i]
  refine (prod_le_prod (fun i _ => (select i).1) (fun i _ => (select i).2.trans (le i))).trans ?_
  rw [prod_mul_distrib]
  exact mul_le_mul_of_nonneg_right
    (prod_le_prod_of_subset_of_one_le (subset_univ _) (fun i _ => fnn i) (fun i _ _ => r.one i))
    (prod_nonneg fun i _ => un i)

theorem inventory_price (a : Snapshot v) (lo : 36 ≤ j) (hi : j < 44)
    (s m d c z : ℕ) (U : Fin n → Lane) (ctl : Controls (Census.actualEntry s m v) U)
    (f : ℕ → ℕ → ℚ) (nn : ∀ i l, 0 ≤ f i l) :
    (d.factorial : ℚ) * evaluate (inventory univ univ (Census.actualEntry s m v)) f d c z ≤
      (leave v a.keep).cost * a.profile.coeff n d *
        applyLanes U f (univ : Finset (Fin n)).toList c z := by
  let xs := (univ : Finset (Fin n)).toList
  have hd : xs.Nodup := Finset.nodup_toList _
  have pos := reinsert _ U f ctl nn ∅ (by simp) xs hd c z
  have bound := separate_inventory _ U f ctl nn univ xs hd d c z
  simp only [xs,Finset.toList_toFinset,inter_univ] at bound
  refine (mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ (d.factorial:ℚ))).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (selected_price a lo hi s m d) (pos.1.trans pos.2)

#print axioms selected_price
#print axioms inventory_price
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
