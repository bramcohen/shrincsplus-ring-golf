import Uniform2754ChainOrderedProofCensus
import Uniform2754HighSourceTop
import HeavyInventory2752
import Uniform2754ChainLateProofSnapshot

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

section
def oldEnd (j : ℕ) := j - j%4 - if j%4 < 2 then 12 else 8

theorem old_lag {j r s : ℕ} (lo : 36 ≤ j) (hi : j < 44)
    (hs : s = if j < 40 then 40 else 44) (old : r ≤ oldEnd j) :
    11 ≤ j+1-r ∧ 11 ≤ s-r ∧ r ≤ 33 := by
  unfold oldEnd at old
  split at hs <;> split at old <;> omega

theorem dated_old {j r : ℕ} (d : ℤ) (lo : 36 ≤ j) (hi : j < 44)
    (old : r ≤ oldEnd j) : dated (j+1) r d ≤ 1 := by
  have a := (old_lag lo hi rfl old).1
  unfold dated
  rw [Nat.sub_eq_zero_of_le a,pow_zero]
  exact min_le_right _ _

theorem dated_bound (j r : ℕ) (d : ℤ) : dated (j+1) r d ≤ 8 := by
  refine (min_le_left _ _).trans ?_
  unfold baseFee priorFee
  split_ifs <;> decide

theorem guard_bound (r : ℕ) : guardUnits r ≤ 16 := by
  unfold guardUnits
  have h : 11 - max 7 (44-r) ≤ 4 := by omega
  exact (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) h).trans (by norm_num)

theorem guard_old {r : ℕ} (hr : r ≤ 33) : guardUnits r = 1 := by
  unfold guardUnits
  rw [show 11 - max 7 (44-r) = 0 by omega,pow_zero]

theorem scale_one (k : Fin 3) (j : ℕ) (lo : 36 ≤ j) (hi : j < 44) :
    degreeScale k.val (j+1) = 1 := by
  have all : ∀ a : Fin 3, ∀ t : Fin 8, degreeScale a.val (t.val + 37) = 1 := by
    decide +kernel
  simpa only [show j-36+37 = j+1 by omega] using all k ⟨j-36,by omega⟩

variable {n j : ℕ} {k : Fin 3} {x : Ticket} {v : Population k n j x} {b y : Bucket n}

theorem release_nonzero (gen : generated v b) (hit : Reentry.Uniform2754.HighSource.history v.H y)
    (i : Fin n) (hi : i ∈ v.R) : v.d i ≠ 0 := by
  obtain ⟨_,_,r,d⟩ := Census.classifyOne gen hit i
  have ne := r.mp hi
  intro eq
  apply ne
  rw [← d,eq]
  rfl

theorem ready_age (gen : generated v b) (hit : Reentry.Uniform2754.HighSource.history v.H y)
    (i : Fin n) (hi : i ∈ v.R) (s : ℕ)
    (ready : v.d i = 0 ∨ 2049 < (1+(v.d i).natAbs)*2^(s-v.r i)) :
    9 ≤ s-v.r i := by
  have large := ready.resolve_left (release_nonzero gen hit i hi)
  have bounds := v.valid i hi
  by_contra low
  have p : (2:ℕ)^(s-v.r i) ≤ 2^8 := Nat.pow_le_pow_right (by decide) (by omega)
  have h := Nat.mul_le_mul (show 1+(v.d i).natAbs ≤ 5 by omega) p
  omega
end

section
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
end

variable {n j : ℕ} {k : Fin 3} {x : Ticket} {v : Population k n j x}
variable {b y : Bucket n}

def joinCap (j r : ℕ) : ℚ := if r ≤ oldEnd j then 1/2048 else 4/2048
def extraCap (j r : ℕ) : ℚ := if r ≤ oldEnd j then 1/2048 else 16/2048

theorem guard_cap (lo : 36 ≤ j) (hi : j < 44) (r : ℕ) :
    guardUnits r / 2048 ≤ extraCap j r := by
  unfold extraCap
  split
  · next h => rw [guard_old (old_lag lo hi rfl h).2.2]
  · exact div_le_div_of_nonneg_right (guard_bound r) (by norm_num)

theorem base_cap (lo : 36 ≤ j) (hi : j < 44) (i : Fin n) (nc : i ∉ v.C) :
    ratePer v i ≤ extraCap j (begins v i) := by
  have bnd : v.base i / 2048 ≤ extraCap j (begins v i) := by
    unfold Population.base datedRate extraCap
    rw [if_neg nc]
    by_cases u : i ∈ v.U
    · rw [if_pos u]
      split <;> norm_num
    have r := (mem_union.mp ((mem_union.mp (v.all i)).resolve_right nc)).resolve_right u
    rw [if_neg u,begins,if_pos r]
    split
    · next h =>
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact_mod_cast dated_old (v.d i) lo hi h
    · apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast (dated_bound j (v.r i) (v.d i)).trans (by decide : 8 ≤ 16)
  unfold ratePer
  rcases le_total (v.base i) (guardUnits (begins v i)) with h|h
  · rw [max_eq_right h]
    exact guard_cap lo hi _
  · rwa [max_eq_left h]

theorem join_cap (gen : generated v b) (hit : Reentry.Uniform2754.HighSource.history v.H y)
    (lo : 36 ≤ j) (hi : j < 44) (s : ℕ) (hs : s = if j < 40 then 40 else 44)
    (i : Fin n) (nc : i ∉ v.C)
    (ready : i ∈ v.R → v.d i = 0 ∨ 2049 < (1+(v.d i).natAbs)*2^(s-v.r i)) :
    1/(2:ℚ)^min 11 (s-begins v i) ≤ joinCap j (begins v i) := by
  unfold joinCap
  split
  · next old =>
      rw [min_eq_left (old_lag lo hi hs old).2.1]
      norm_num
  · have age : 9 ≤ s-begins v i := by
      unfold begins
      split
      · next r => exact ready_age gen hit i r s (ready r)
      · next nr =>
          have u := (mem_union.mp ((mem_union.mp (v.all i)).resolve_right nc)).resolve_left nr
          rw [if_pos u]
          split at hs <;> omega
    have h : (2:ℚ)^9 ≤ 2^min 11 (s-begins v i) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    exact (one_div_le_one_div_of_le (by norm_num) h).trans (by norm_num)

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
