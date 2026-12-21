import Uniform2754IncompleteD1IdleCost
import Uniform2754LatePrefixPhysicalMove

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix

variable {n j t : ℕ} {k : Fin 3} {x : Ticket} {y : Fin n → Ticket} {tr : Trace n j}
variable {s : State} {mode i : ℕ}

theorem idleFacts (h : Legal k x y tr) (le : t ≤ j) (noneAt : atTime tr t = none)
    (pending : s.pending = queued tr t)
    (center : s.center = (active k x y tr t).card)
    (survive : i = (survivors k x y tr t).card)
    (eq : mode = modeOf x y tr t) :
    idleAllowed (rowFor k n j) t s mode = true ∧
    idleTest (rowFor k n j) t s i mode = decision k x y tr t ∧
    (t = j → i = s.center) := by
  have service : servesAt s mode = true ↔ free x tr t := by
    rw [(mode_spec h t).2.1]
    simp [servesAt,pending,eq]
  have stay : i = s.center ↔ stays k x y tr t := by
    rw [center,survive,survivors_card]
  refine ⟨?_,?_,fun e => stay.mpr (e.symm ▸ h.last)⟩
  · simp only [idleAllowed,rowFor,Bool.or_eq_true,beq_iff_eq,service,bne_iff_ne]
    by_cases last : t = j
    · exact .inl (.inl last)
    by_cases f : free x tr t
    · exact .inl (.inr f)
    have lt : t < j := lt_of_le_of_ne le last
    have no : tr ⟨t,lt⟩ = none := by simpa [atTime,lt] using noneAt
    rw [center]
    exact .inr (card_pos.mpr (h.idle _ no f)).ne'
  · rw [decision,noneAt]
    have notFree : (!servesAt s mode) = true ↔ ¬ free x tr t := by
      rw [←service]
      cases servesAt s mode <;> decide
    simp only [idleTest,rowFor,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,notFree,stay]

theorem idlePhysical (h : Legal k x y tr) (le : t ≤ j) (noneAt : atTime tr t = none)
    (pending : s.pending = queued tr t)
    (center : s.center = (active k x y tr t).card)
    (survive : i = (survivors k x y tr t).card)
    (eq : mode = modeOf x y tr t) :
    let v := idleAction (rowFor k n j) t s i mode
    physicalMove k x y tr t = {v with weight := 1, shift := 0} := by
  have test := (idleFacts h le noneAt pending center survive eq).2.1
  have cases' : idleTest (rowFor k n j) t s i mode = .old ∨
      idleTest (rowFor k n j) t s i mode = .skip := by
    unfold idleTest
    split <;> simp
  dsimp only
  unfold physicalMove paired addedAt descriptor idleAction
  rw [noneAt,←test,←pending,←survive,←eq]
  rcases cases' with e|e <;> simp [e,joined]

#print axioms idleFacts
#print axioms idlePhysical
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
