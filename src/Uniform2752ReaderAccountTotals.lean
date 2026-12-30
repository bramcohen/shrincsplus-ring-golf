import Uniform2752ReaderAccounts

/-! Use the common seed count on live exteriors and zero elsewhere.
Each pair can have a different account. Only a lower bound on its
seed component by the common count is required. -/
namespace Uniform2754.Compiler.Tape.ReaderService.Account
open Finset Outer.Joint.ExtMeterB.Seed
open Short2755.Windows (floorQ)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {Ω A S : Type} (live : Ω → Prop) (seeds : {w // live w} → ℕ)

def shared (w : Ω) : ℚ := if h : live w then seeds ⟨w,h⟩ else 0

theorem shared_nn (w : Ω) : 0 ≤ shared live seeds w := by
  unfold shared
  split <;> positivity

theorem shared_live (w : {w // live w}) : shared live seeds w.val = seeds w := by
  rw [shared, dif_pos w.property]

variable (acc : Ω → A → S → Account) (fee : Ω → A → S → ℚ)

theorem shared_budget
    (nn : ∀ w a s, (acc w a s).Nonnegative)
    (bound : ∀ w : {w // live w}, ∀ a s, (seeds w : ℚ) ≤ (acc w.val a s).Jx)
    (paid : ∀ w a s, (acc w a s).charge ≤ fee w a s) (w : Ω) (a : A) (s : S) :
    floorQ * shared live seeds w + (acc w a s).H0 + middlePrice * (acc w a s).Z +
      (acc w a s).Hu + floorQ * (acc w a s).star ≤ fee w a s := by
  have le : shared live seeds w ≤ (acc w a s).Jx := by
    by_cases h : live w
    · rw [shared, dif_pos h]
      exact bound ⟨w,h⟩ a s
    · rw [shared, dif_neg h]
      exact (nn w a s).2.2.2.2
  refine le_trans ?_ (paid w a s)
  unfold charge
  have h : 0 ≤ floorQ := by unfold floorQ; positivity
  exact add_le_add (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left le h) le_rfl) le_rfl) le_rfl) le_rfl

end
end Uniform2754.Compiler.Tape.ReaderService.Account
