import HeavyHistoryHead2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

variable (v : Data) (k : Fin 3) (j : ℕ) (l : Timeline) (z : Fin 11)

abbrev Setting := Fin 11 → Option (Fin 4)
abbrev Values := Setting → Setting → ℚ
def empty : Setting := fun _ => none

def mix (P : Values) :=
  normal v * P empty empty + ∑ z : Fin 11, ∑ i : Fin 4,
    (free v j (time z i) * P (atOne z none) (atOne z (some i)) +
     force v j (time z i) * P (atOne z (some i)) (atOne z none))

def used (f a : Setting) :=
  (f = empty ∧ a = empty) ∨ ∃ z i,
    (0 < free v j (time z i) ∧ f = atOne z none ∧ a = atOne z (some i)) ∨
    (0 < force v j (time z i) ∧ f = atOne z (some i) ∧ a = atOne z none)

theorem mix_le (P Q : Values) (le : ∀ f a, used v j f a → P f a ≤ Q f a) :
    mix v j P ≤ mix v j Q := by
  refine add_le_add (mul_le_mul_of_nonneg_left (le _ _ (.inl ⟨rfl,rfl⟩)) (normal_nn v))
    (sum_le_sum fun z _ => sum_le_sum fun i _ => add_le_add ?_ ?_)
  · rcases (free_nn v j (time z i)).eq_or_lt with h|h
    · rw [← h,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (le _ _ (.inr ⟨z,i,.inl ⟨h,rfl,rfl⟩⟩)) h.le
  rcases (force_nn v j (time z i)).eq_or_lt with h|h
  · rw [← h,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (le _ _ (.inr ⟨z,i,.inr ⟨h,rfl,rfl⟩⟩)) h.le

theorem mix_scale (P : Values) (u : ℚ) :
    mix v j (fun f a => u * P f a) = u * mix v j P := by
  simp only [mix,mul_add,mul_sum]
  apply congrArg₂ (· + ·) (mul_left_comm _ _ _)
  exact sum_congr rfl fun z _ => sum_congr rfl fun i _ =>
    congrArg₂ (· + ·) (mul_left_comm _ _ _) (mul_left_comm _ _ _)

theorem pre_mix (q : ℕ) (hj : j < 36) :
    preGuard v k q j l = initial k q (l 0).fromState * mix v j (total v k j l) :=
  pre_eq v k j l q hj

#print axioms mix_le
#print axioms mix_scale
#print axioms pre_mix
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
