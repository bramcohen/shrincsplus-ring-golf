import HeavyMeetingGate2752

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
open Reentry.MiddleBand
open _root_.Uniform2752.Spill (hits)
open WordTariff
variable (j : ℕ)

theorem flag_eq :
    (physicalPath k a r j z).toState.2.val =
      (2*(physicalPath k a r j z).fromState.2.val +
        (decide (∃ i ∈ actual k a r z, j < time z i ∧ time z i ≤ 35)).toNat) % 8 := by
  have seen : (∃ i ∈ actual k a r z, j < time z i ∧ time z i ≤ 35) ↔
      ∃ i : Fin 4, j < 4*z.val+i.val ∧ 4*z.val+i.val ≤ 35 ∧ centralMiss k a r (4*z.val+i.val) := by
    simp only [actual,mem_filter,mem_univ,true_and,time,and_assoc,and_left_comm,and_comm]
  simp only [physicalPath,boundaryState,Reentry.LargePort.MiddleBook.flag,seen]
  by_cases s : ∃ i : Fin 4, j < 4*z.val+i.val ∧ 4*z.val+i.val ≤ 35 ∧
    centralMiss k a r (4*z.val+i.val) <;> simp [s]

theorem accepts_actual (h : blocked k a r j) :
    accepts j z (physicalPath k a r j z) (actual k a r z) :=
  ⟨actual_at k a r z j h, flag_eq k a r z j⟩

theorem toll_eq (h : blocked k a r j) (v : Data) (free : Option (Fin 4)) :
    toll v j z (physicalPath k a r j z) free (actual k a r z) =
      ∏ i ∈ free.elim (actual k a r z) (actual k a r z).erase,
        if time z i = j then 1 else (v.miss (time z i) : ℚ) / 2^88 :=
  if_pos (accepts_actual k a r z j h)

#print axioms flag_eq
#print axioms accepts_actual
#print axioms toll_eq
end Meeting
end
end Uniform2752.Heavy.Middle
