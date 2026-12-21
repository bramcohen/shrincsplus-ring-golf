import Uniform2754LatePrefixEligible

/-! The idle branch records the old cohort exactly on dates where
it must supply a rank test. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix
variable {y : Fin n → Ticket} {tr : Trace n j} {t : ℕ} {s : State}
variable {μ : Fin n → ℕ} {p : ℚ} {i : Fin n}

theorem state_pending (h : Legal k x y tr)
    (inv : Inventory (rowFor k n j) t s (busy k x y tr t) (observed k x y tr t))
    (center : s.center = (active k x y tr t).card) :
    s.pending = queued tr t := by
  have e := inv.busy
  rw [State.busy,center,busy_size h] at e
  cases a : s.pending <;> cases b : queued tr t <;> simp [a,b] at e ⊢

theorem idle_logic (h : Legal k x y tr) (le : t ≤ j) (e : atTime tr t = none)
    (center : s.center = (active k x y tr t).card) (pend : s.pending = queued tr t) :
    idleOK (rowFor k n j) t s (modeOf x y tr t) = true ∧
    idleCheck (rowFor k n j) t s (survivors k x y tr t).card (modeOf x y tr t) =
      decision k x y tr t := by
  have freeEq := (mode_spec h t).2.1
  constructor
  · simp [idleOK,rowFor,center,pend,←freeEq]
    by_cases last : t = j
    · simp [last]
    have lt := lt_of_le_of_ne le last
    by_cases f : free x tr t
    · simp [f]
    have hit := h.idle ⟨t,lt⟩ (by simpa [atTime,lt] using e) f
    simp [hit.ne_empty]
  · cases q : queued tr t <;> simp [q,idleCheck,decision,e,rowFor,center,pend,freeEq,survivors_card]

#print axioms idle_logic
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
