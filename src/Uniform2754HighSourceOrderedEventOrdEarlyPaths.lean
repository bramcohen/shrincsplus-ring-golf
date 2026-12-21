import Uniform2754HighSourceOrderedEventOrdEarlyScan
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.OfFn

/-! Expand a compressed daily scan at its retained boundaries. -/
namespace Uniform2754.EarlyReplay.Scan
open Finset
open scoped Classical
noncomputable section

variable {X : Type} (K : X → Matrix)

def pathCost : (n : ℕ) → (Fin (n+1) → X) → (Fin n → State) → Matrix
  | 0, f, _, a, b => K (f 0) a b
  | n+1, f, σ, a, b =>
    K (f 0) a (σ 0) * pathCost n (fun i => f i.succ) (fun i => σ i.succ) (σ 0) b

theorem pathCost_nn (hk : ∀ x i j, 0 ≤ K x i j)
    (n : ℕ) (f : Fin (n+1) → X) (σ : Fin n → State) (a b : State) :
    0 ≤ pathCost K n f σ a b := by
  induction n generalizing a with
  | zero => exact hk _ _ _
  | succ n ih => exact mul_nonneg (hk _ _ _) (ih _ _ _)

theorem expand (n : ℕ) (f : Fin (n+1) → X) (a b : State) :
    product K (List.ofFn f) a b = ∑ σ : Fin n → State, pathCost K n f σ a b := by
  induction n generalizing a with
  | zero => simp [List.ofFn_succ, product, pathCost]
  | succ n ih =>
    rw [List.ofFn_succ, product,
      ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => State)), Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => ?_
    rw [ih, mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    simp [pathCost]

#print axioms expand
end
end Uniform2754.EarlyReplay.Scan
