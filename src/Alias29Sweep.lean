import Alias29Corners
namespace Alias29.Transform
open Finset
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
def sweep : (n : ℕ) → ((Fin n → Fin 2) → ℤ) → ℤ
  | 0,f => f (fun _ => 0)
  | n+1,f => sweep n (fun s => f (Fin.cons 0 s)) - sweep n (fun s => f (Fin.cons 1 s))
theorem evalSweep (n : ℕ) (f : (Fin n → Fin 2) → ℤ) :
    (sweep n f : ℚ) = ∑ s, (f s : ℚ) * ∏ i, sign (s i) := by
  induction n with
  | zero =>
    rw [sweep,Fintype.sum_unique]
    simp
    congr 2
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    rw [sweep,Int.cast_sub,ih,ih,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Fin 2)),
      Fintype.sum_prod_type,Fin.sum_univ_two]
    simp only [Fin.consEquiv_apply,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
    have a : sign 0 = 1 := by simp [sign]
    have b : sign 1 = -1 := by simp [sign]
    simp [a,b,sub_eq_add_neg]
    rfl
def diff (n : ℕ) (lim : ℕ) (g : (Fin n → ℕ) → ℕ) (b : Fin n → ℕ) : ℤ :=
  sweep n fun s => if ∀ i, b i + (s i).val ≤ lim then (g (fun i => b i + (s i).val):ℤ) else 0
theorem diffEq (n lim : ℕ) (g : (Fin n → ℕ) → ℕ) (b : Fin n → ℕ) :
    (diff n lim g b : ℚ) = coeff (fun _ => lim) (fun a => (g a:ℚ)) b := by
  rw [diff,evalSweep,corners]
  apply sum_congr rfl
  intro s _
  by_cases h : ∀ i, b i + (s i).val ≤ lim
  · rw [if_pos h,if_pos (show corner b s ≤ (fun _ => lim) from h),Int.cast_natCast]
    rfl
  · rw [if_neg h,if_neg (show ¬corner b s ≤ (fun _ => lim) from h),Int.cast_zero,zero_mul]
#print axioms diffEq
end Alias29.Transform
