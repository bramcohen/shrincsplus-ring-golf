import Uniform2754HighSourceOrderedEventOrdTransferWords

/-! Incoming price inequalities can be verified separately for each
child word. Their product bounds the partition over distinct histories. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
open Finset RunChain
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

namespace RequestChain
variable {σ ι : Type} (C : RequestChain σ)

structure Prices (n : ℕ) where
  price : ℕ → σ → ℝ
  factor : ℕ → ℝ
  closing : ℝ
  factor_nn : ∀ t, 0 ≤ factor t
  start : ∀ x ∈ C.states 10, C.initial x ≤ price 10 x
  step : ∀ t, 10 ≤ t → t < 10+n → ∀ y ∈ C.states (t+1),
    ∑ x ∈ C.states t, price t x * C.edge t x y ≤ factor t * price (t+1) y
  last : ∑ x ∈ C.states (10+n), price (10+n) x * (∑ U, C.finish x U) ≤ closing

variable {C} {n : ℕ} (P : C.Prices n)

def Prices.bound := (∏ i ∈ range n, P.factor (10+i)) * P.closing

theorem Prices.partition :
    ∑ x ∈ C.states 10, C.initial x * C.total n 10 x ≤ P.bound := by
  let z := fun k => ∑ x ∈ C.states (10+k), P.price (10+k) x * C.total (n-k) (10+k) x
  have aux (k : ℕ) (hk : k ≤ n) :
      ∑ x ∈ C.states 10, C.initial x * C.total n 10 x ≤
        (∏ i ∈ range k, P.factor (10+i)) * z k := by
    induction k with
    | zero =>
      simp only [range_zero,prod_empty,one_mul,z,Nat.add_zero,Nat.sub_zero]
      exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_right (P.start x hx) (C.total_nn _ _ _)
    | succ k ih =>
      rw [prod_range_succ, mul_assoc]
      refine (ih (by omega)).trans (mul_le_mul_of_nonneg_left ?_
        (prod_nonneg fun i _ => P.factor_nn _))
      have h : n-k = n-(k+1)+1 := by omega
      simp only [z,h,total,mul_sum,← Nat.add_assoc]
      rw [sum_comm]
      refine sum_le_sum fun y hy => ?_
      simp only [← mul_assoc,← sum_mul]
      exact mul_le_mul_of_nonneg_right (P.step _ (by omega) (by omega) y hy)
        (C.total_nn _ _ _)
  refine (aux n le_rfl).trans (mul_le_mul_of_nonneg_left ?_
    (prod_nonneg fun i _ => P.factor_nn _))
  simpa only [z,Nat.sub_self,total] using P.last

theorem Prices.estimate (f : ι → ℕ → Slice) (F : Finset ι)
    (sep : Schedule.Separate f F (n+2) 9) :
    ∑ i ∈ F, C.mass n (f i) ≤ P.bound :=
  (C.mass_le f n F sep).trans P.partition

#print axioms Prices.estimate
end RequestChain
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl

/-! The all-empty trajectory pays at least one. Removing it leaves
the excess over one available to all other histories together. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
open Finset RunChain
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

namespace RequestChain
variable {σ ι : Type} (C : RequestChain σ)

theorem follow_nn (f : ℕ → Slice) (n t : ℕ) (x : σ) : 0 ≤ C.follow f n t x := by
  induction n generalizing t x with
  | zero =>
    rw [follow]
    split
    · exact C.finish_nn _ _
    · exact le_rfl
  | succ n ih =>
    rw [follow]
    split
    · exact sum_nonneg fun y _ => mul_nonneg (C.edge_nn _ _ _) (ih _ _)
    · exact le_rfl

structure EmptyRoute (n : ℕ) where
  state : ℕ → σ
  valid : ∀ t, 10 ≤ t → t ≤ 10+n → state t ∈ C.states t
  blank : ∀ t, 10 ≤ t → t ≤ 10+n → C.visible (state t) = ∅
  start : 1 ≤ C.initial (state 10)
  step : ∀ t, 10 ≤ t → t < 10+n → 1 ≤ C.edge t (state t) (state (t+1))
  last : 1 ≤ C.finish (state (10+n)) ∅

variable {C} {n : ℕ} (E : C.EmptyRoute n)

include E in
theorem EmptyRoute.one_le : 1 ≤ C.mass n (fun _ => ∅) := by
  have aux (k t : ℕ) (ht : 10 ≤ t) (hk : t+k = 10+n) :
      1 ≤ C.follow (fun _ => ∅) k t (E.state t) := by
    induction k generalizing t with
    | zero =>
      rw [follow, E.blank t ht (by omega), if_pos rfl]
      rw [show t = 10+n by omega]
      exact E.last
    | succ k ih =>
      rw [follow, E.blank t ht (by omega), if_pos rfl]
      exact (one_le_mul_of_one_le_of_one_le (E.step t ht (by omega))
        (ih (t+1) (by omega) (by omega))).trans
        (single_le_sum (f := fun y => C.edge t (E.state t) y *
          C.follow (fun _ => ∅) k (t+1) y)
          (fun y _ => mul_nonneg (C.edge_nn _ _ _) (C.follow_nn _ _ _ _))
          (E.valid (t+1) (by omega) (by omega)))
  exact (one_le_mul_of_one_le_of_one_le E.start (aux n 10 le_rfl rfl)).trans
    (single_le_sum (f := fun x => C.initial x * C.follow (fun _ => ∅) n 10 x)
      (fun x _ => mul_nonneg (C.initial_nn _) (C.follow_nn _ _ _ _))
      (E.valid 10 le_rfl (by omega)))

include E in
theorem excess_le [DecidableEq ι] (P : C.Prices n) (f : ι → ℕ → Slice) (F : Finset ι)
    (e : ι) (he : e ∉ F) (hf : f e = fun _ => ∅)
    (sep : Schedule.Separate f (insert e F) (n+2) 9) :
    ∑ i ∈ F, C.mass n (f i) ≤ P.bound - 1 := by
  have h := P.estimate f _ sep
  rw [sum_insert he, hf] at h
  exact le_sub_iff_add_le'.mpr ((add_le_add E.one_le le_rfl).trans h)

#print axioms excess_le
end RequestChain
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
