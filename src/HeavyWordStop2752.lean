import HeavyReadCount2752

namespace Uniform2752.Heavy.Middle
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Words
open Read

def raw (a : Fin 5) (w : Word) : Fin 5 :=
  ⟨firstDiff a.val 4 0 w,by have := (diff_range a.val 4 0 w).2; omega⟩

def toggle (b : Word) : Word ≃ Word where
  toFun w i := xor (b i) (w i)
  invFun w i := xor (b i) (w i)
  left_inv w := by funext i; cases b i <;> cases w i <;> rfl
  right_inv w := by funext i; cases b i <;> cases w i <;> rfl

def exitAt (a : Fin 5) (b w : Word) := raw a (toggle b w)

theorem exit_val (a : Fin 5) (b w : Word) : (exitAt a b w).val = stop a b w := rfl

def multiplicity (a d : Fin 5) : ℕ :=
  if d.val = 4 then 2^a.val
  else if a.val ≤ d.val then 2^(3+a.val-d.val) else 0

set_option maxRecDepth 12000 in
theorem raw_count : ∀ a d : Fin 5,
    (univ.filter fun w : Word => raw a w = d).card = multiplicity a d := by
  decide +kernel

theorem exit_count (a : Fin 5) (b : Word) (d : Fin 5) :
    (univ.filter fun w : Word => exitAt a b w = d).card = multiplicity a d := by
  rw [← raw_count a d]
  apply card_bij' (fun w _ => toggle b w) (fun w _ => (toggle b).symm w)
  · intro w hw
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hw).2⟩
  · intro w hw
    simp only [mem_filter,mem_univ,true_and,exitAt,Equiv.apply_symm_apply]
    exact (mem_filter.mp hw).2
  · exact fun w _ => (toggle b).symm_apply_apply w
  · exact fun w _ => (toggle b).apply_symm_apply w

theorem exit_sum {A : Type} [AddCommMonoid A] (a : Fin 5) (b : Word) (f : Fin 5 → A) :
    ∑ w : Word, f (exitAt a b w) = ∑ d : Fin 5, multiplicity a d • f d := by
  simp_rw [← exit_count a b,← sum_const,sum_filter]
  rw [sum_comm]
  simp

#print axioms exit_val
#print axioms raw_count
#print axioms exit_count
#print axioms exit_sum
end Words
end
end Uniform2752.Heavy.Middle
