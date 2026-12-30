import HeavyMeetingCommon2752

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

open Paths Reentry.LargePort.MiddleBook
attribute [local irreducible] Finset.univ
variable {q : ℕ} (k : Fin 3) (a : Fin q → Ticket) (r : Ticket) (z : Fin 11)
variable {L : Type} [Fintype L] (e : L ≃ ↥(labels k a r z))

open Reentry.MiddleBand
open _root_.Uniform2752.Spill (hits)

abbrev ends (l : Fin q) :=
  (Event.path k (a l)).site (4*z.val+4) = (Event.path k r).site (4*z.val+4)

theorem end_count :
    (∑ l ∈ labels k a r z, if ends k a r z l then 1 else 0) =
      number k a r (z.val+1) := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,number,show 4*(z.val+1) = 4*z.val+4 by omega]
  apply congrArg Finset.card
  ext l
  simp only [hits,visit,mem_filter,mem_univ,true_and]
  exact ⟨fun h => h.2,fun h => ⟨present (Event.tapes k a) (Event.path k r)
    (4*z.val) (l:=l) (i:=4) le_rfl h,h⟩⟩

theorem survivor_count :
    survivors (bits (Event.turn r) (4*z.val)) (draw k a r z ∘ e) =
      number k a r (z.val+1) := by
  rw [← end_count,← sum_coe_sort (labels k a r z) (fun l => if ends k a r z l then 1 else 0),
    ← Equiv.sum_comp e]
  unfold survivors
  exact sum_congr rfl fun j _ => live_eq (Event.tapes k a) (Event.path k r)
    (e j).val (4*z.val) _ (start_first _ _ _ (e j))

#print axioms end_count
#print axioms survivor_count
end Meeting
end
end Uniform2752.Heavy.Middle
