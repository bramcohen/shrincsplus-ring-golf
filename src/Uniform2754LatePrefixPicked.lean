import Uniform2754LatePrefixDue
import Uniform2754LatePrefixChoiceSum

/-! Every positive completion determines one physical choice.
Its action and unweighted transition are recoverable from that choice. -/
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

def picked (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) (t : ℕ) : Choice n :=
  ⟨survivors k x y tr t,drawAt x y tr t,selection k x y tr t⟩

theorem picked_mem (z : Core k x y tr t s μ p) (h : Legal k x y tr)
    (rest : resting k x y tr t) (le : t ≤ j) :
    let r := rowFor k n j
    picked k x y tr t ∈ physicalChoices (previous x t) r t (s.reset r t)
      (busy k x y tr t) (observed k x y tr t) (active k x y tr t) := by
  have center : (s.reset (rowFor k n j) t).center = (active k x y tr t).card := by
    unfold State.reset; split <;> exact z.center
  have pend := state_pending h z.counts.reset center
  obtain ⟨_,mem,mode⟩ := actual_draw x y tr t
  have ok : drawAt x y tr t ∈ legalDraws (rowFor k n j) t (s.reset (rowFor k n j) t)
      (survivors k x y tr t).card := by
    unfold legalDraws
    rw [center,pend,if_neg]
    · exact mem
    · simp only [rowFor,Bool.and_eq_true,beq_iff_eq,bne_iff_ne]
      rintro ⟨rfl,no⟩
      exact no (survivors_card.mpr h.last)
  refine List.mem_flatMap.mpr ⟨survivors k x y tr t,mem_toList.mpr
    (mem_powerset.mpr (filter_subset _ _)),?_⟩
  refine List.mem_flatMap.mpr ⟨_,ok,List.mem_map.mpr ⟨_,?_,rfl⟩⟩
  rw [pend,mode]
  exact selected_mem z h rest le

def Plan.action (c : Bool) : Plan n → Option (Action n)
  | .idle => none
  | .direct _ u v _ => some (.inl (u,v))
  | .pair _ _ u w => some (.inr fun z => if z = c then u else w)

theorem selected_action (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) (t : ℕ) :
    (selection k x y tr t).action (Event.turn x t) = atTime tr t := by
  unfold selection
  cases atTime tr t with
  | none => rfl
  | some a =>
    cases a with
    | inl uv => cases uv; rfl
    | inr l =>
      have eq (c : Bool) : (fun z => if z = c then l c else l (!c)) = l := by
        funext z
        cases z <;> cases c <;> rfl
      simp only [Plan.action,eq]

def Choice.move (r : Row) (t : ℕ) (s : State) (a : Bool) (u : Choice n) :=
  u.plan.move r t s u.keep.card (u.draw.mode s.pending a)

theorem picked_move (h : Legal k x y tr) (le : t ≤ j)
    (center : s.center = (active k x y tr t).card) (pend : s.pending = queued tr t) :
    (picked k x y tr t).move (rowFor k n j) t s (previous x t) = physicalMove k x y tr t := by
  simp only [Choice.move,picked,pend,(actual_draw x y tr t).2.2]
  exact selected_move h le center pend

#print axioms picked_mem
#print axioms picked_move
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
