import Uniform2754LatePrefixSelection

/-! Every legal selection is listed. -/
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

theorem selected_mem (z : Core k x y tr t s μ p) (h : Legal k x y tr)
    (rest : resting k x y tr t) (le : t ≤ j) :
    let r := rowFor k n j
    selection k x y tr t ∈ plans r t (s.reset r t) (survivors k x y tr t).card
      (modeOf x y tr t) (available k x y tr t) := by
  have inv := z.counts.reset
  have center : (s.reset (rowFor k n j) t).center = (active k x y tr t).card := by
    unfold State.reset; split <;> exact z.center
  have pend := state_pending h inv center
  dsimp only [selection]
  cases e : atTime tr t with
  | none => exact idle_plan _ (idle_logic h le e center pend).1
  | some a =>
    have lt : t < j := by
      by_contra no
      simp [atTime,no] at e
    cases a with
    | inl q =>
      obtain ⟨u,v⟩ := q
      have use := singles_iff.mpr ⟨v,e⟩
      exact direct_plan inv lt (use_mem h (mem_union_left _ use))
        (enabled_use z h rest _ (.inl ⟨use,rfl⟩)) _ _
    | inr l =>
      have choice : tr ⟨t,lt⟩ = some (.inr l) := by simpa [atTime,lt] using e
      have stay := (survivors_card.mpr (h.double ⟨t,lt⟩ l choice).1).trans center.symm
      have use (b : Bool) : l b ∈ waiting tr (t+1) := waiting_iff.mpr ⟨l,b,e,rfl⟩
      have mem (b : Bool) := use_mem h (mem_union_right (singles tr t) (use b))
      have age (b : Bool) := enabled_use z h rest 8 (.inr ⟨use b,rfl⟩)
      apply pair_plan inv lt stay (mem _) (age _) (mem _) (age _)
      intro eq
      have ne := pair_injective h ⟨t,lt⟩ l choice eq
      cases a : Event.turn x t <;> simp [a] at ne

#print axioms selected_mem
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
