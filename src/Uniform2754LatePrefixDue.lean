import Uniform2754LatePrefixDrawFold
import Uniform2754LatePrefixSelectedMove
import Uniform2754LatePrefixSelected

/-! Recover the pending pair and read the three bits for a choice. -/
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

def due (tr : Trace n j) : ℕ → Option (Bool → Fin n)
  | 0 => none
  | u+1 =>
    match atTime tr u with
    | some (.inr l) => some l
    | _ => none

def previous (x : Ticket) : ℕ → Bool
  | 0 => false
  | t+1 => Event.turn x t

def drawAt (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) (t : ℕ) : Draw :=
  match due tr t with
  | none => ⟨Event.turn x t,false,false⟩
  | some l =>
    let a := previous x t
    ⟨Event.turn x t, Event.turn (y (l a)) t, Event.turn (y (l (!a))) t⟩

theorem due_queued (tr : Trace n j) (t : ℕ) :
    (due tr t).isSome = queued tr t := by
  cases t with
  | zero => rfl
  | succ u =>
    simp only [due,queued,paired]
    cases atTime tr u with
    | none => rfl
    | some a => cases a <;> rfl

theorem due_iff {l : Bool → Fin n} :
    due tr t = some l ↔ ∃ u : Fin j, t = u.val+1 ∧ tr u = some (.inr l) := by
  constructor
  · cases t with
    | zero => intro h; cases h
    | succ u =>
      rw [due,atTime]
      by_cases lt : u < j
      · rw [dif_pos lt]
        cases h : tr ⟨u,lt⟩ with
        | none => simp
        | some a =>
          cases a with
          | inl => simp
          | inr b =>
            intro e
            have : b = l := Option.some.inj e
            exact ⟨_,rfl,this ▸ h⟩
      · simp [lt]
  · rintro ⟨u,rfl,h⟩
    simp [due,atTime,u.isLt,h]

theorem due_wait :
    i ∈ waiting tr t ↔ ∃ l z, due tr t = some l ∧ l z = i := by
  constructor
  · intro hit
    obtain ⟨u,l,z,time,e,eq⟩ := (mem_filter.mp hit).2
    exact ⟨l,z,due_iff.mpr ⟨u,time.symm,e⟩,eq⟩
  · rintro ⟨l,z,e,eq⟩
    obtain ⟨u,time,h⟩ := due_iff.mp e
    exact mem_filter.mpr ⟨mem_univ _,u,l,z,time.symm,h,eq⟩

theorem actual_draw (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) (t : ℕ) :
    (drawAt x y tr t).c = Event.turn x t ∧
    drawAt x y tr t ∈ draws (queued tr t) ∧
    (drawAt x y tr t).mode (queued tr t) (previous x t) = modeOf x y tr t := by
  refine ⟨by unfold drawAt; split <;> rfl,draw_mem _ _ ?_,?_⟩
  · rw [←due_queued]
    cases e : due tr t <;> simp [drawAt,e]
  · cases t with
    | zero => rfl
    | succ u =>
      simp only [drawAt,due,queued,paired,modeOf,previous]
      cases atTime tr u with
      | none => rfl
      | some a => cases a <;> rfl

#print axioms actual_draw
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
