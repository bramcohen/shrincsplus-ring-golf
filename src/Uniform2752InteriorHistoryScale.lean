import Uniform2752InteriorHistoryPayment
import Uniform2752InteriorBandPhysicalProgram

/-! One handoff multiplier for a whole trace, independent of how many
local alternatives lead to the same successor. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open InteriorFoldRecur Uniform2752InteriorBandValue Uniform2752InteriorBandTargets
open Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Batch

variable {X : Type} (g : Program X) (i : Fin 11) (r : ℚ)

def scaled : Program X :=
  { g with w := fun b s x => g.w b s x / (if b = i.val then r else 1) }

theorem path_scaled (s : X) (p : Fin 11 → X) :
    pathW (scaled g i r).w 0 s p = pathW g.w 0 s p / r := by
  unfold pathW
  simp only [scaled, Nat.zero_add, Finset.prod_div_distrib]
  have e : (∏ j : Fin 11, if j.val = i.val then r else 1) = r := by
    rw [prod_eq_single_of_mem i (mem_univ _)]
    · exact if_pos rfl
    · exact fun j _ ne => if_neg (fun h => ne (Fin.ext h))
  rw [e]

theorem charge_scaled (u : Program.Trace X 11) :
    (scaled g i r).charge u = g.charge u / r := by
  unfold Program.charge
  rw [path_scaled]
  simp only [scaled]
  ring

theorem mixture_scaled (ds : List Change) (rate : ℕ → ℚ) (w : Change → X → ℚ) (x : X) :
    mixture ds (fun d => rate d / r) w x = mixture ds rate w x / r := by
  induction ds with
  | nil => simp [mixture]
  | cons d ds ih =>
    simp only [mixture,List.map_cons,List.sum_cons] at *
    rw [ih]
    ring

variable {k : Fin 3} {q : ℕ} {F : Family k q} {c : Case} {p : Inputs}
    {v e : ℕ → State → ℚ} {f : Kernel}

theorem scaled_bound (a : Program State) (hr : 0 < r)
    (hm : a.mark = mark) (full : FullPayment F c a)
    (len : p.blocks.length = 11)
    (checked : (scaled a i r).Checked p State v e)
    (recur : RecurTarget p.den p.front p.T0 p.T4 p.blocks p.initial)
    (ev : p.roundedValue = some (f k q c (previous k q c))) :
    avg (fun b => avg (F.toPaths.sched selected c b)) ≤ r * kernelCost f k q c := by
  have summed := (scaled a i r).fiber_bound (F.toPaths.members selected c)
    (trace c) (fun x => fee F x / r) (by
      intro u
      rw [← sum_div, charge_scaled]
      exact div_le_div_of_nonneg_right (marked_payment F c a hm full u) hr.le)
  have bound := checked.value_bound recur ev
  rw [len] at bound
  have h := summed.trans bound
  simp only [fee, ← sum_div, ← sum_mul] at h
  rw [PathsAt.average, kernelCost, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  rw [mul_comm r]
  exact (div_le_iff₀ hr).mp h

#print axioms path_scaled
#print axioms charge_scaled
#print axioms mixture_scaled
#print axioms scaled_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
