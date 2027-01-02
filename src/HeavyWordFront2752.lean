import HeavyWordTariff2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff

-- Match the three FirstMix coefficients at 7ffe19d081.
def mass (v : Data) (i : Fin 7) := (v.front i : ℚ) / 2^224

def normal (v : Data) :=
  mass v 0 + ∑ d : Fin 6, mass v d.succ / 2^(d.val+2)

def free (v : Data) (j t : ℕ) :=
  ∑ d : Fin 6, ∑ i ∈ range (d.val+1), if j+i+1 = t then mass v d.succ / 2^(i+1) else 0

def force (v : Data) (j t : ℕ) :=
  ∑ d : Fin 6, if j+d.val+1 = t then mass v d.succ / 2^(d.val+2) else 0

theorem normal_nn (v : Data) : 0 ≤ normal v := by
  unfold normal mass
  exact add_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity)

theorem free_nn (v : Data) (j t : ℕ) : 0 ≤ free v j t := by
  unfold free mass
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> positivity

theorem force_nn (v : Data) (j t : ℕ) : 0 ≤ force v j t := by
  unfold force mass
  exact sum_nonneg fun _ _ => by split <;> positivity

theorem early (v : Data) {j : ℕ} {z : Fin 11} (hz : z.val < (j+1)/4) (a : Fin 4) :
    free v j (time z a) = 0 ∧ force v j (time z a) = 0 := by
  have le : time z a ≤ j := by unfold time; omega
  exact ⟨sum_eq_zero fun d _ => sum_eq_zero fun i _ =>
    if_neg (show j+i+1 ≠ time z a by omega), sum_eq_zero fun d _ =>
    if_neg (show j+d.val+1 ≠ time z a by omega)⟩

#print axioms normal_nn
#print axioms free_nn
#print axioms force_nn
#print axioms early
end WordTariff
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
