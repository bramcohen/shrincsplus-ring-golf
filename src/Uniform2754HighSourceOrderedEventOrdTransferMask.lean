import Uniform2754HighSourceOrderedEventOrdTransferCompact

/-! The edge mask specifies which of two parents serves a child.
A positive edge pays for one copy at the base price. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
namespace RequestForest

def splits (left right : Bool) (n : ℕ) : Finset (ℕ × ℕ) :=
  match left,right with
  | false,false => if n = 0 then {(0,0)} else ∅
  | true,false => if n = 0 then ∅ else {(n,0)}
  | false,true => if n = 0 then ∅ else {(0,n)}
  | true,true => if n < 2 then ∅ else
      (range (n-1)).image (fun i => (i+1,n-(i+1)))

theorem split_iff (u v : Bool) (n a b : ℕ) :
    (a,b) ∈ splits u v n ↔ a+b = n ∧ decide (0 < a) = u ∧ decide (0 < b) = v := by
  cases u <;> cases v <;> simp only [splits] <;> split <;>
    simp only [mem_singleton,notMem_empty,Prod.mk.injEq,decide_eq_true_eq,decide_eq_false_iff_not,
      mem_image,mem_range,false_iff] <;> try omega
  constructor
  · rintro ⟨i,hi,ha,hb⟩
    omega
  · intro h
    exact ⟨a-1,by omega,by omega,by omega⟩

def splitCost (l r : ℝ) (u v : Bool) (n : ℕ) : ℝ :=
  ∑ p ∈ splits u v n, l^(p.1-1)*r^(p.2-1)

theorem split_both (l r : ℝ) (n : ℕ) :
    splitCost l r true true (n+2) = ∑ i ∈ range (n+1), l^i*r^(n-i) := by
  rw [splitCost,splits,if_neg (by omega),sum_image]
  · apply sum_congr (by simp)
    intro i _
    simp only [Nat.add_sub_cancel]
    rw [show n+2-(i+1)-1 = n-i by omega]
  · intro i _ j _ h
    exact Nat.succ.inj (congrArg Prod.fst h)

theorem split_bound {l r : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r) (u v : Bool) (n : ℕ) :
    splitCost l r u v (n+2) ≤ splitCost l r u v 2 * (l+r)^n := by
  cases u <;> cases v
  · simp [splitCost,splits]
  · simp [splitCost,splits,pow_succ' r]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr (by linarith) n) hr
  · simp [splitCost,splits,pow_succ' l]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl (by linarith) n) hl
  · rw [split_both,split_both l r 0]
    simpa using mixed_bound hl hr n

#print axioms split_bound
end RequestForest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
/-! A fixed pattern of nonempty edges on a ring. Reindex the right
factors by the neighbour permutation before summing the splits. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
namespace RequestForest
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem ring_mask (σ : Equiv.Perm ι) (l r w : ι → ℝ) (u v : ι → Bool) (n : ι → ℕ)
    (C : ι → ℕ → ℕ → ℝ)
    (hn : ∀ i a b, 0 ≤ C i a b)
    (hc : ∀ i a b, decide (0 < a) = u i → decide (0 < b) = v (σ i) →
      C i a b ≤ w i * l i ^ (a-1) * r (σ i) ^ (b-1)) :
    (∑ p ∈ Fintype.piFinset (fun i => splits (u i) (v i) (n i)),
      ∏ i, C i (p i).1 (p (σ i)).2) ≤
      ∏ i, w i * splitCost (l i) (r i) (u i) (v i) (n i) := by
  simp only [splitCost,mul_sum]
  rw [prod_univ_sum]
  refine sum_le_sum fun p hp => ?_
  have hm (i : ι) := (split_iff (u i) (v i) (n i) (p i).1 (p i).2).mp
      (Fintype.mem_piFinset.mp hp i)
  calc
    _ ≤ ∏ i, w i * l i ^ ((p i).1-1) * r (σ i) ^ ((p (σ i)).2-1) :=
      prod_le_prod (fun i _ => hn i _ _) (fun i _ => hc i _ _ (hm i).2.1 (hm (σ i)).2.2)
    _ = _ := by
      simp only [prod_mul_distrib]
      rw [Equiv.prod_comp σ (fun i => r i ^ ((p i).2-1)),mul_assoc]

#print axioms ring_mask
end RequestForest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
/-! For hidden parents the two nonempty outputs have a joint factor.
Each single output has unit base cost and can use q itself. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
namespace RequestForest

def maskWeight (q : ℝ) (u v : Bool) : ℝ :=
  if u && v then 1+2*q else if u || v then 1 else 0

theorem parentCost_nn {q : ℝ} (hq : 0 ≤ q) (M a b : ℕ) : 0 ≤ parentCost q M a b :=
  sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hq _) (Nat.cast_nonneg _)

theorem parent_mask {q l r : ℝ} (hq : 0 ≤ q) (hl : q ≤ l) (hr : q ≤ r)
    {u v : Bool} (h : u = true → v = true → radius q ≤ l ∧ radius q ≤ r)
    (M a b : ℕ) (ha : decide (0 < a) = u) (hb : decide (0 < b) = v) :
    parentCost q M a b ≤ maskWeight q u v * l^(a-1) * r^(b-1) := by
  subst u v
  cases a with
  | zero =>
    cases b with
    | zero =>
      rw [parentCost_eq]
      simp [partialMass,forkWays,maskWeight]
    | succ b =>
      simpa [maskWeight] using (parentCost_right hq M b).trans (pow_le_pow_left₀ hq hr b)
  | succ a =>
    cases b with
    | zero =>
      simpa [maskWeight] using (parentCost_left hq M a).trans (pow_le_pow_left₀ hq hl a)
    | succ b =>
      obtain ⟨hl',hr'⟩ := h (by simp) (by simp)
      have hr0 : 0 ≤ radius q := le_trans (by positivity) (radius_spec hq).1
      refine (parentCost_both hq M a b).trans ?_
      simp [maskWeight]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hl' _) (by positivity))
        (pow_le_pow_left₀ hr0 hr' _) (pow_nonneg hr0 _)
        (mul_nonneg (by positivity) (pow_nonneg (hq.trans hl) _))

#print axioms parent_mask
end RequestForest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
/-! For each child use a letter for zero, one, or at least two requests.
The q price absorbs the extra copies separately at each position. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
namespace RequestForest

def letterCost (e q l r : ℝ) (u v : Bool) (n : ℕ) : ℝ :=
  if n < 2 then splitCost l r u v n else e/q * splitCost l r u v 2

theorem split_nn {l r : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r) (u v : Bool) (n : ℕ) :
    0 ≤ splitCost l r u v n :=
  sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hl _) (pow_nonneg hr _)

theorem pay_extra {e q l r : ℝ} (he : 0 ≤ e) (hl : 0 ≤ l) (hr : 0 ≤ r)
    (u v : Bool) (n : ℕ) (h : 2 ≤ n → 0 < q ∧ e*(l+r) ≤ q) :
    e^(n-1)*splitCost l r u v n ≤ q^(n-1)*letterCost e q l r u v n := by
  unfold letterCost
  split
  next hn => rw [show n-1 = 0 by omega,pow_zero,pow_zero]
  next hn =>
    obtain ⟨hq,hq'⟩ := h (by omega)
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
    rw [Nat.add_comm 2 m,show m+2-1 = m+1 by omega]
    calc
      _ ≤ e^(m+1)*(splitCost l r u v 2 * (l+r)^m) :=
        mul_le_mul_of_nonneg_left (split_bound hl hr u v m) (pow_nonneg he _)
      _ = (e*(l+r))^m * (e*splitCost l r u v 2) := by rw [mul_pow,pow_succ]; ring
      _ ≤ q^m * (e*splitCost l r u v 2) := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hq' _) (mul_nonneg he (split_nn hl hr _ _ _))
      _ = _ := by rw [pow_succ,mul_assoc,← mul_assoc q,mul_div_cancel₀ _ hq.ne']

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem ring_compressed (σ : Equiv.Perm ι) (e q l r w : ι → ℝ) (u v : ι → Bool) (n : ι → ℕ)
    (C : ι → ℕ → ℕ → ℝ)
    (he : ∀ i, 0 ≤ e i) (hl : ∀ i, 0 ≤ l i) (hr : ∀ i, 0 ≤ r i)
    (hw : ∀ i, 0 ≤ w i) (hq : ∀ i, 2 ≤ n i → 0 < q i ∧ e i*(l i+r i) ≤ q i)
    (hn : ∀ i a b, 0 ≤ C i a b)
    (hc : ∀ i a b, decide (0 < a) = u i → decide (0 < b) = v (σ i) →
      C i a b ≤ w i * l i ^ (a-1) * r (σ i) ^ (b-1)) :
    (∏ i, e i ^ (n i-1)) *
      (∑ p ∈ Fintype.piFinset (fun i => splits (u i) (v i) (n i)),
        ∏ i, C i (p i).1 (p (σ i)).2) ≤
    (∏ i, q i ^ (n i-1)) *
      ∏ i, w i * letterCost (e i) (q i) (l i) (r i) (u i) (v i) (n i) := by
  refine (mul_le_mul_of_nonneg_left (ring_mask σ l r w u v n C hn hc)
    (prod_nonneg fun i _ => pow_nonneg (he i) (n i-1))).trans ?_
  rw [← prod_mul_distrib,← prod_mul_distrib]
  refine prod_le_prod (fun i _ => mul_nonneg (pow_nonneg (he i) _)
    (mul_nonneg (hw i) (split_nn (hl i) (hr i) _ _ _))) ?_
  intro i _
  rw [mul_left_comm _ (w i),mul_left_comm _ (w i)]
  exact mul_le_mul_of_nonneg_left (pay_extra (he i) (hl i) (hr i) _ _ _ (hq i)) (hw i)

#print axioms ring_compressed
end RequestForest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
