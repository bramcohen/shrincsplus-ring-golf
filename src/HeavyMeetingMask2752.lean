import HeavyMeetingInterval2752
import HeavyWordCoefficient2752

namespace Uniform2752.Heavy.Middle
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Meeting
open Read Words

open _root_.Short2755.Primary.RootGame.Alias29
open Contacts
open _root_.Alias29.Digest (Ticket)
set_option maxRecDepth 14000

variable {H : Type} (p : Tapes H) (w : Path) (l : H) (s : ℕ) (a : Fin 5)


theorem missed_iff {R : Type} (below : R → R → Fin 4 → Bool) (z y : R)
    (h : first p w l s a) (i : Fin 4) :
    i ∈ missed below z y a (exit p w l s a) ↔
      (p.pos l (s+i.val) = w.site (s+i.val) →
        p.dir l (s+i.val) = w.dir (s+i.val) ∧ below z y i = true) := by
  rw [missed,mem_filter,mem_univ,true_and,interval_iff p w l s a h _ (by omega)]
  by_cases lo : a.val ≤ i.val
  · by_cases hi : i.val ≤ (exit p w l s a).val
    · rw [directions p w l s a i lo hi]
      simp [lo,hi,Nat.not_lt.mpr lo,Nat.not_lt.mpr hi]
    simp [hi,lt_of_not_ge hi]
  simp [lo,lt_of_not_ge lo]

theorem live_eq (h : first p w l s a) :
    live (exit p w l s a) = if p.pos l (s+4) = w.site (s+4) then 1 else 0 := by
  unfold live
  rw [interval_iff p w l s a h 4 le_rfl]
  split <;> split <;> omega

#print axioms missed_iff
#print axioms live_eq
end Meeting
end
end Uniform2752.Heavy.Middle
