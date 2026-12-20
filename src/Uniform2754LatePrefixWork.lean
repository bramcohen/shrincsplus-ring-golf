import Uniform2754LatePrefixPhysicalMove
import Uniform2754LatePrefixSignals

/-! A present-block flag means that at least one lane was observed
or was selected to become pending. A pending selection advances to a
real observation by the horizon. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix
variable {y : Fin n → Ticket} {tr : Trace n j} {t : ℕ} {s : State}

def working (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) (t : ℕ) :=
  (touched k x y tr t ∪ waiting tr (t+1)).Nonempty

theorem activation_iff (tr : Trace n j) (t : ℕ) :
    (atTime tr t).isSome = true ↔ (newUses tr t).Nonempty := by
  cases e : atTime tr t with
  | none => simp [uses_idle e]
  | some a =>
    cases a with
    | inl q => obtain ⟨i,z⟩ := q; simp [uses_single e]
    | inr p => simp [(uses_pair e).1]

theorem work_iff (h : Legal k x y tr) (t : ℕ) :
    working k x y tr t ↔ (active k x y tr t).card ≠ 0 ∨
      queued tr t = true ∨ (atTime tr t).isSome = true := by
  have q : (waiting tr t).Nonempty ↔ queued tr t = true := by
    rw [←card_pos,(mode_spec h t).1]
    cases queued tr t <;> decide
  rw [working,touched,busy,union_assoc,←newUses,union_nonempty,union_nonempty,q,
    ←card_pos,activation_iff]
  simp only [Nat.pos_iff_ne_zero, or_assoc]

theorem signal_trace (h : Legal k x y tr) (t : ℕ) (eq : s.center = (active k x y tr t).card) :
    (physicalMove k x y tr t).extra = true ∨ s.center ≠ 0 ∨
      (physicalMove k x y tr t).fresh = true ↔ working k x y tr t := by
  have leave : decision k x y tr t = .leave → (atTime tr t).isSome = true := by
    unfold decision
    cases atTime tr t with
    | some a => simp
    | none => simp only; split <;> simp
  rw [work_iff h,eq]
  simp only [physicalMove,descriptor,Bool.or_eq_true,decide_eq_true_eq]
  tauto

theorem working_observed (w : working k x y tr t) :
    ∃ i, t < observed k x y tr (j+1) i ∨ j < t := by
  obtain ⟨i,mem⟩ := w
  refine ⟨i,?_⟩
  by_cases le : t ≤ j
  · left
    rcases mem_union.mp mem with now|wait
    · exact (lastObs_bound _ _ _).2.2 (t+1) (by omega) (mem_touched.mp now)
    · obtain ⟨u,p,z,e,choice,rfl⟩ := (mem_filter.mp wait).2
      have hit : p z ∈ touched k x y tr (t+1) := mem_union.mpr (.inl (mem_union.mpr (.inr wait)))
      have later : t+2 ≤ observed k x y tr (j+1) (p z) :=
        (lastObs_bound _ _ _).2.2 (t+2) (by omega) (mem_touched.mp hit)
      omega
  · exact .inr (by omega)

#print axioms signal_trace
#print axioms working_observed
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
