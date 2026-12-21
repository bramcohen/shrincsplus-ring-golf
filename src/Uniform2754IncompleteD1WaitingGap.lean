import Uniform2754IncompleteD1TurnFees
import Uniform2754LatePrefixGap

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

variable {n j t : ℕ} {k : Fin 3} {x : Ticket} {y : Fin n → Ticket}
variable {b : Trace n j} {w : WaitingPair n} {z : TurnCase n}

theorem waitingGap (legal : Legal k x y b)
    (wait : waitingAt x b t = some w)
    (eq : realized (active k x y b t) (some w) x y t = z) :
    gap k x (y w.inner) (t+1) = innerOffset w z ∧
    gap k x (y w.outer) (t+1) = outerOffset w z := by
  cases t with
  | zero => contradiction
  | succ t =>
    cases h : atTime b t with
    | none => simp [waitingAt,h] at wait
    | some a =>
      cases a with
      | inl a => simp [waitingAt,h] at wait
      | inr p =>
        have lt : t < j := by
          by_contra no
          simp [atTime,no] at h
        have action : b ⟨t,lt⟩ = some (.inr p) := by simpa [atTime,lt] using h
        simp only [waitingAt,h,Option.some.injEq] at wait
        subst w z
        exact ⟨pair_gap legal action (Event.turn x t),pair_gap legal action (!(Event.turn x t))⟩

theorem activeSmall {i : Fin n} (mem : i ∈ active k x y b t)
    (nz : gap k x (y i) (t+1) ≠ 0) : priorFee (gap k x (y i) (t+1)) = 1 := by
  rw [active_gap mem] at nz ⊢
  cases e : Event.turn (y i) t <;> cases f : Event.turn x t <;>
    simp [e,f,priorFee,Bool.toNat] at nz ⊢

#print axioms waitingGap
#print axioms activeSmall
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
