import HeavyLastSelected2752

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

namespace Target.Owners
open GuardPower.Exchange PhysicalRanks
variable {q : ℕ} (k : Fin 3)

namespace Visits
open Donor

variable {n : ℕ} {X : Type} [Fintype X] [DecidableEq X] {E : X → X → Prop}
  {b : X → ℚ} {e : X → X → ℚ} {R A : Finset X} {F : Finset (Fin n → Fin q)}
  (u : Log.Budget E b e R A F) (f : Fin n → Fin q) (i : Fin q)
  (tested : Bool) (W : Finset (Tape k)) (a : Tape k) (release : Fin n → ℕ)
variable (S : Finset (Fin q))

def InRange (start r : ℕ) :=
  (i ∈ S ∧ r < start) ∨ ∃ w, f w = i ∧ u.date w ≤ r ∧ r < release w

theorem in_dates (r : ℕ) (ws : List (Fin n)) :
    r ∈ covered u release ws ↔ ∃ w ∈ ws, u.date w ≤ r ∧ r < release w := by
  induction ws with
  | nil => simp [covered]
  | cons w ws ih =>
    rw [covered,mem_union,mem_Ico,ih]
    constructor
    · rintro (h|⟨z,hz,h⟩)
      · exact ⟨w,List.mem_cons_self,h⟩
      exact ⟨z,List.mem_cons_of_mem _ hz,h⟩
    rintro ⟨z,hz,h⟩
    rcases List.mem_cons.mp hz with rfl|mem
    · exact Or.inl h
    exact Or.inr ⟨z,mem,h⟩

theorem range_iff (start r : ℕ) :
    r ∈ allDates u f i release S start ↔ InRange u f i release S start r := by
  by_cases hi : i ∈ S <;>
    simp only [allDates,InRange,hi,if_true,if_false,mem_union,mem_Ico,Nat.zero_le,
      true_and,false_and,false_or,in_dates,member]
end Visits

end Target.Owners
#print axioms Target.Owners.Visits.in_dates
#print axioms Target.Owners.Visits.range_iff
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
