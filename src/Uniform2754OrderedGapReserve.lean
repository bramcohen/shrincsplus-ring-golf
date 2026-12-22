import Uniform2754OrderedGapDirectedTail
import Uniform2754OrderedGapPaidStep

-- Uniform2754OrderedGapStarting
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
open Contacts Paths Batch Finset
open _root_.Uniform2754.Small.Packed.Columns
noncomputable section
set_option maxHeartbeats 2600000

/-- Allows regrouping and upward rounding between adjacent steps. -/
def CoveredBy (n : ℕ) (X Y : Bill) :=
  ∀ (F : Prices) (D : ℕ → ℚ), (∀ t, 0 ≤ D t) → Monotone D →
    (∀ i w, 0 ≤ F i w ∧ F i w ≤ D (min n (recentCount w))) → X F D ≤ Y F D

variable {n u a : ℕ} {P : Policy} {X Y Z : Bill}

theorem Step.before (s : Step n u a P Y Z) (h : CoveredBy n X Y) : Step n u a P X Z := by
  intro F D dn dm cap
  refine le_trans (h _ _ (growth_nn dn n) (growth_mono n dm) ?_) (s F D dn dm cap)
  intro i w
  exact chooseCost_bounds (growth_nn dn n _) _ _

theorem Step.after (s : Step n u a P X Y) (h : CoveredBy n Y Z) : Step n u a P X Z :=
  fun F D dn dm cap => (s F D dn dm cap).trans (h F D dn dm cap)

def startingRows (n cut : ℕ) (v : ℕ → ℕ) : Bill := fun F D =>
  ∑ k ∈ range (n+1), if k ≤ cut then Directed.state (v k) * F false (origin k)
    else ((v k:ℚ)/2^124) * D k

theorem start_rows {cut : ℕ} {v : ℕ → ℕ} (hu : 0 < u)
    (cert : ∀ k ≤ n, n.choose k * (u-1)^(n-k) * (if k ≤ cut then 2^102 else 2^124)
      ≤ v k * u^n) : CoveredBy n (root n u) (startingRows n cut v) := by
  intro F D _ _ cap
  simp only [root,starting,liftPrices,startingRows,sum_div]
  refine sum_le_sum fun k hk => ?_
  have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
  have h := cert k hk'
  have right := cap false (origin k)
  rw [←mul_assoc,mul_div_right_comm]
  split
  · rename_i e
    rw [if_pos e] at h
    apply mul_le_mul_of_nonneg_right _ right.1
    unfold Directed.state
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast h
  · rename_i e
    rw [if_neg e] at h
    refine mul_le_mul ?_ ?_ right.1 (by positivity)
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      exact_mod_cast h
    · simpa only [recentCount,origin,Nat.add_zero,min_eq_right hk'] using right.2

#print axioms Step.before
#print axioms start_rows
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward

-- Uniform2754OrderedGapPropagation
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
open Contacts Paths Batch Finset
open _root_.Uniform2754.Small.Packed.Columns
noncomputable section
set_option maxHeartbeats 2600000

def reserve (n : ℕ) (v : ℕ → ℕ) : Bill := fun _ D =>
  ∑ t ∈ range (n+1), ((v t:ℚ)/2^124) * D t

structure Propagation (n v : ℕ) (T : ℕ → ℕ) : Prop where
  start : v * 2^102 ≤ T 0
  step : ∀ r < n, T r * (2*n+12) ≤ T (r+1) * (128*(r+1))

theorem Propagation.bound {n v : ℕ} {T : ℕ → ℕ} (h : Propagation n v T)
    (r : ℕ) (hr : r ≤ n) :
    (v:ℚ)/2^124 * grantMass n r ≤ (T r:ℚ)/2^226 := by
  induction r with
  | zero =>
    have e : (v:ℚ) * 2^102 ≤ T 0 := by exact_mod_cast h.start
    simp only [grantMass,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,mul_one]
    exact le_trans (le_of_eq (show (v:ℚ)/2^124 = v*2^102/2^226 by ring))
      (div_le_div_of_nonneg_right e (by positivity))
  | succ r ih =>
    have cert : (T r:ℚ)*(2*n+12:ℚ) ≤ (T (r+1):ℚ)*(128*(r+1:ℚ)) := by
      exact_mod_cast h.step r hr
    calc
      _ = ((v:ℚ)/2^124 * grantMass n r) * ((2*n+12:ℚ)/(128*(r+1))) := by
        rw [grantMass,grantMass,pow_succ _ r,Nat.factorial_succ]
        push_cast
        field_simp
      _ ≤ ((T r:ℚ)/2^226) * ((2*n+12:ℚ)/(128*(r+1))) :=
        mul_le_mul_of_nonneg_right (ih (by omega)) (by positivity)
      _ ≤ _ := by
        field_simp
        linarith only [cert]

theorem reserve_bound {n : ℕ} {v : ℕ → ℕ} {T : ℕ → ℕ → ℕ}
    (cert : ∀ t ≤ n, Propagation n (v t) (T t)) (D : ℕ → ℚ) (pos : ∀ t, 0 ≤ D t)
    (F : Prices) :
    reserve n v F (growth n D) ≤
      ∑ t ∈ range (n+1), ∑ r ∈ range (n+1), ((T t r:ℚ)/2^226) * D (min n (t+r)) := by
  simp only [reserve,growth,mul_sum,←mul_assoc]
  refine sum_le_sum fun t ht => sum_le_sum fun r hr => ?_
  exact mul_le_mul_of_nonneg_right
    ((cert t (Nat.le_of_lt_succ (mem_range.mp ht))).bound r
      (Nat.le_of_lt_succ (mem_range.mp hr))) (pos _)

theorem merge_tail {fresh skipped next : ℕ}
    (h : fresh * 32 + skipped ≤ next * 2^107) :
    (fresh:ℚ)/2^226 + Directed.bill skipped ≤ (next:ℚ)/2^124 := by
  have e : (fresh:ℚ) * 32 + skipped ≤ next * (2:ℚ)^107 := by exact_mod_cast h
  unfold Directed.bill
  calc
    _ = ((fresh:ℚ)*32 + skipped)/2^231 := by ring
    _ ≤ (next:ℚ)*2^107/2^231 := div_le_div_of_nonneg_right e (by positivity)
    _ = _ := by ring

#print axioms reserve_bound
#print axioms merge_tail
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
