import Uniform2752InteriorParamGrowth

/-! The strict terminal recurrence counts ordered completions. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Contacts.GuardMask
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

def finishStrict (W : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, i => if i = 15 then 1 else 0
  | h+1, i => ∑ j ∈ range 16, W j *
      (if (i ||| j) = i then 0 else finishStrict W h (i ||| j))

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem sumHead {h : ℕ} (f : (Fin (h+1) → Y) → ℕ) :
    ∑ p, f p = ∑ y : Y, ∑ p : Fin h → Y, f (Fin.cons y p) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Y) _ _ (fun _ => rfl)).symm

theorem finish_count (m : Y → ℕ) (small : ∀ x, m x < 16) (h i : ℕ) :
    finishStrict (cnt m) h i =
      ∑ p : Fin h → Y, score m i (List.ofFn p) := by
  induction h generalizing i with
  | zero =>
    rw [sum_eq_single_of_mem Fin.elim0 (mem_univ _)
      (fun x _ ne => (ne (funext fun j => Fin.elim0 j)).elim)]
    simp [finishStrict,score]
  | succ h ih =>
    rw [finishStrict,sum_range16 m small
      (fun j => if (i ||| j) = i then 0 else finishStrict (cnt m) h (i ||| j)),sumHead]
    refine sum_congr rfl fun y _ => ?_
    simp only [List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,score]
    by_cases eq : (i ||| m y) = i
    · simp [eq]
    · simp only [if_neg eq,ih]

def strictRow (inside outside : ℕ → ℕ) (h : ℕ) :=
  ∑ i ∈ range 16, inside i * finishStrict outside h i

theorem strict_count (a : X → ℕ) (m : Y → ℕ)
    (ha : ∀ x, a x < 16) (hm : ∀ x, m x < 16) (c h : ℕ) :
    strictRow (cnt (orTuple a (n := c))) (cnt m) h =
      ∑ v : Fin c → X, ∑ p : Fin h → Y, score m (orTuple a v) (List.ofFn p) := by
  unfold strictRow
  rw [sum_range16 _ (orTuple_lt a ha) (finishStrict (cnt m) h)]
  exact sum_congr rfl fun _ _ => finish_count m hm _ _

def interleave (h : ℕ) : ((Fin h → Fin 6) × (Fin h → Y)) ≃ (Fin h → Fin 6 × Y) where
  toFun p i := (p.1 i,p.2 i)
  invFun f := (fun i => (f i).1, fun i => (f i).2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem offset_count (a : X → ℕ) (m : Fin 6 × Y → ℕ)
    (ha : ∀ x, a x < 16) (hm : ∀ x, m x < 16) (c h : ℕ) :
    (∑ o : Fin h → Fin 6, ∑ v : Fin c → X, ∑ w : Fin h → Y,
      score m (orTuple a v) (List.ofFn (fun i => (o i,w i)))) =
        strictRow (cnt (orTuple a (n := c))) (cnt m) h := by
  rw [strict_count a m ha hm,sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (interleave h) _ _ (fun _ => rfl)

#print axioms sumHead
#print axioms finish_count
#print axioms strict_count
#print axioms offset_count
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
