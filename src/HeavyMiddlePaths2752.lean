import HeavyMiddleFold2752

/-! HeavyMiddlePaths2752. A single tariff is fixed before filtering
by adjusted exit counts. Labels may encode both matrix indices. -/
namespace Uniform2752.Heavy.Middle
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {I L : Type} [Fintype I] [Fintype L] {n : ℕ}

structure Label (I : Type) where
  test : ℕ
  action : Block I

abbrev Stage (I L : Type) := L → Label I

def limited (b : Stage I L) (e : ℕ) : Block I :=
  ⟨fun i j => ∑ l ∈ univ.filter (fun l => (b l).test ≤ e), (b l).action.plain i j,
   fun i j => ∑ l ∈ univ.filter (fun l => (b l).test ≤ e), (b l).action.change i j⟩

theorem dot_sum (v g : Vec I) (S : Finset L) (X : L → I → I → ℚ) :
    dot v (right (fun i j => ∑ l ∈ S, X l i j) g) =
      ∑ l ∈ S, dot v (right (X l) g) := by
  unfold dot right
  rw [sum_comm (s:=S)]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum]
  simp only [sum_mul]
  rw [sum_comm]

theorem pair_limited (s t : Vec I × Vec I) (b : Stage I L) (e : ℕ) :
    pair s (pull (limited b e) t) =
      ∑ l ∈ univ.filter (fun l => (b l).test ≤ e), pair (push s (b l).action) t := by
  have plus (v x y : Vec I) : dot v (x+y) = dot v x + dot v y := by
    simp [dot,mul_add,sum_add_distrib]
  simp_rw [step]
  simp only [pair,pull,plus,limited,sum_add_distrib]
  rw [dot_sum _ _ _ (fun l => (b l).action.plain),
    dot_sum _ _ _ (fun l => (b l).action.change),dot_sum _ _ _ (fun l => (b l).action.plain)]

def maximum : {n : ℕ} → (Fin n → Stage I L) → (Fin n → L) → ℕ
  | 0, _, _ => 0
  | _+1, B, f => max (B 0 (f 0)).test (maximum (fun i => B i.succ) (fun i => f i.succ))

def path (B : Fin n → Stage I L) (s t : Vec I × Vec I) (f : Fin n → L) :=
  pair ((List.ofFn fun i => (B i (f i)).action).foldl push s) t

def capped (B : Fin n → Stage I L) (s t : Vec I × Vec I) (e : ℕ) :=
  pair s ((List.ofFn fun i => limited (B i) e).foldr pull t)

theorem path_sum (B : Fin n → Stage I L) (s t : Vec I × Vec I) (e : ℕ) :
    capped B s t e = ∑ f : Fin n → L, if maximum B f ≤ e then path B s t f else 0 := by
  induction n generalizing s with
  | zero => simp [capped,maximum,path]
  | succ n ih =>
    rw [capped,List.ofFn_succ,List.foldr_cons,pair_limited,sum_filter,
      ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => L))
        (fun f => if maximum B f ≤ e then path B s t f else 0),Fintype.sum_prod_type]
    refine sum_congr rfl fun l _ => ?_
    by_cases h : (B 0 l).test ≤ e
    · rw [if_pos h]
      change capped (fun i : Fin n => B i.succ) (push s (B 0 l).action) t e = _
      rw [ih]
      refine sum_congr rfl fun f _ => ?_
      simp only [Fin.consEquiv_apply,maximum,Fin.cons_zero,Fin.cons_succ,max_le_iff,h,
        true_and,path,List.ofFn_succ,List.foldl_cons]
    · simp only [Fin.consEquiv_apply,maximum,Fin.cons_zero,max_le_iff,h,false_and,
        if_false,sum_const_zero]

#print axioms dot_sum
#print axioms pair_limited
#print axioms path_sum
end
end Uniform2752.Heavy.Middle
