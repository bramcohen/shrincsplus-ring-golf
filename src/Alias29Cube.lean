import Alias29Sweep
import Mathlib.Data.Fintype.BigOperators
namespace Alias29.Transform
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
def total (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => total f n + f n
theorem total_eq (f : ℕ → ℤ) (n : ℕ) : total f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,sum_range_succ]
def cube (lim : ℕ) : (n : ℕ) → ((Fin n → ℕ) → ℤ) → ℤ
  | 0,f => f (fun _ => 0)
  | n+1,f => total (fun a => cube lim n (fun s => f (Fin.cons a s))) (lim+1)
theorem grid (lim n : ℕ) (f : (Fin n → ℕ) → ℤ) :
    cube lim n f = ∑ s : Fin n → Fin (lim+1), f (fun i => (s i).val) := by
  induction n with
  | zero =>
    rw [cube,Fintype.sum_unique]
    congr 1
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    rw [cube,total_eq,← Fin.sum_univ_eq_sum_range,
      ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Fin (lim+1))), Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    rw [ih]
    refine sum_congr rfl fun s _ => ?_
    apply congrArg f
    funext i
    cases i using Fin.cases <;> simp
theorem cube_eq (lim n : ℕ) (f : (Fin n → ℕ) → ℤ) :
    (cube lim n f:ℚ) = ∑ b ∈ box (fun _ : Fin n => lim), (f b:ℚ) := by
  rw [grid,Int.cast_sum]
  apply sum_bij (fun s _ i => (s i).val)
  · intro s _
    exact (inside _ _).mpr (fun i => Nat.le_of_lt_succ (s i).isLt)
  · intro s _ t _ h
    exact funext fun i => Fin.ext (congrFun h i)
  · intro b hb
    exact ⟨fun i => ⟨b i,Nat.lt_succ_of_le ((inside _ _).mp hb i)⟩,mem_univ _,rfl⟩
  · intros; rfl
#print axioms cube_eq
end Alias29.Transform
