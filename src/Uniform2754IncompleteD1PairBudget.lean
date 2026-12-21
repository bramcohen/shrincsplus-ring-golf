import Uniform2754LatePrefixModes
import Uniform2754LatePrefixBox
import Uniform2754LatePrefixTurns

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix

variable {n t : ℕ} {k : Fin 3} {P : Ticket → Prop} {H : Conditions n}

def parentTurn (P : Ticket → Prop) (t : ℕ) (c : Bool) (x : Ticket) := P x ∧ Event.turn x t = c

def pairTurns (H : Conditions n) (t : ℕ) (i o : Fin n) (d e : Bool) :=
  prescribe H {i,o} t (fun b => if b = i then d else e)

theorem pairWeight (hi : t < 46) (ready : Exposed k t P)
    {i o : Fin n} (ne : i ≠ o) (left : Exposed k t (H i)) (right : Exposed k t (H o))
    (c d e : Bool) :
    weight (parentTurn P t c) (pairTurns H t i o d e) = weight P H / 8 := by
  have both : ∀ b ∈ ({i,o} : Finset (Fin n)), Exposed k t (H b) := by
    intro b hb
    simp only [mem_insert,mem_singleton] at hb
    rcases hb with rfl|rfl <;> assumption
  unfold weight parentTurn pairTurns
  rw [turnExact ready hi c,prescribe_prob H {i,o} hi both,
    card_insert_of_notMem (show i ∉ ({o} : Finset (Fin n)) by simpa using ne),card_singleton]
  ring

theorem pairBudget (hi : t < 46) (ready : Exposed k t P)
    {i o : Fin n} (ne : i ≠ o) (left : Exposed k t (H i)) (right : Exposed k t (H o))
    (a reb : Bool) (f : ℕ → ℚ) :
    (sumBits fun c => sumBits fun d => sumBits fun e =>
      weight (parentTurn P t c) (pairTurns H t i o d e) *
        ((PairPrice.charge reb a c d e : ℚ) * f (pairMode a c d))) =
    weight P H * ((List.range 3).map fun m => (modeWeight true reb m : ℚ) / 4 * f m).sum := by
  rw [←pair_average a reb f]
  simp only [sumBits,pairWeight hi ready ne left right]
  ring

theorem pairCovers {i o : Fin n} (ne : i ≠ o) {y : Fin n → Ticket} (h : history H y) :
    history (pairTurns H t i o (Event.turn (y i) t) (Event.turn (y o) t)) y := by
  intro b
  refine ⟨h b,?_⟩
  simp only [mem_insert,mem_singleton]
  rintro (rfl|rfl)
  · simp
  · simp [Ne.symm ne]

#print axioms pairBudget
#print axioms pairCovers
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
