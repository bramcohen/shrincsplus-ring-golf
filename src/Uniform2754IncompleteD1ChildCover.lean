import Uniform2754IncompleteD1ExactLayer

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000
set_option Elab.async false
namespace Prefix
namespace LoadFamily

variable {n j t : ℕ}
abbrev Demand (n j : ℕ) := Ticket → (Fin n → Ticket) → Trace n j → Prop
abbrev Budget := (State → ℚ) → ℚ

def childCover (t : ℕ) (valid : Frame n j → Prop) (D : Demand n j) (B : Budget) :=
  ∃ l : List (Frame n j), (∀ v ∈ l, valid v) ∧
    (∀ x y b, D x y b → ∃ v ∈ l, Frame.holds (t+1) v x y b) ∧
    ∀ f : State → ℚ, (∀ s, 0 ≤ f s) → (l.map fun v => Frame.allowance v f).sum ≤ B f

variable {V : Frame n j → Prop} {D E : Demand n j} {B C : Budget}

theorem childCover.weaken (h : childCover t V D B)
    (sub : ∀ x y b, E x y b → D x y b)
    (le : ∀ f : State → ℚ, (∀ s, 0 ≤ f s) → B f ≤ C f) : childCover t V E C := by
  obtain ⟨l,ok,hit,pay⟩ := h
  exact ⟨l,ok,fun x y b he => hit x y b (sub x y b he),
    fun f nn => (pay f nn).trans (le f nn)⟩

theorem childCover.empty (no : ∀ x y b, ¬ D x y b)
    (nn : ∀ f : State → ℚ, (∀ s, 0 ≤ f s) → 0 ≤ B f) : childCover t V D B :=
  ⟨[],fun _ hv => (List.not_mem_nil hv).elim,fun x y b p => (no x y b p).elim,nn⟩

theorem childCover.single (v : Frame n j) (ok : V v)
    (hit : ∀ x y b, D x y b → Frame.holds (t+1) v x y b)
    (le : ∀ f : State → ℚ, (∀ s, 0 ≤ f s) → Frame.allowance v f ≤ B f) :
    childCover t V D B :=
  ⟨[v],fun v' hv => (List.mem_singleton.mp hv).symm ▸ ok,fun x y b p => ⟨v,List.mem_singleton.mpr rfl,hit x y b p⟩,
    fun f hf => by rw [List.map_singleton,List.sum_singleton]; exact le f hf⟩

theorem childCover.add (h : childCover t V D B) (g : childCover t V E C) :
    childCover t V (fun x y b => D x y b ∨ E x y b) (fun f => B f + C f) := by
  obtain ⟨l,ok,hit,pay⟩ := h
  obtain ⟨m,good,reach,cost⟩ := g
  refine ⟨l++m,?_,?_,?_⟩
  · intro v hv
    exact (List.mem_append.mp hv).elim (ok v) (good v)
  · intro x y b h
    rcases h with h|h
    · obtain ⟨v,hv,p⟩ := hit x y b h
      exact ⟨v,List.mem_append.mpr (.inl hv),p⟩
    obtain ⟨v,hv,p⟩ := reach x y b h
    exact ⟨v,List.mem_append.mpr (.inr hv),p⟩
  intro f nn
  rw [List.map_append,List.sum_append]
  exact add_le_add (pay f nn) (cost f nn)

theorem childCover.collect {I : Type} [DecidableEq I] (A : Finset I) (d : I → Demand n j) (cost : I → Budget)
    (each : ∀ i ∈ A, childCover t V (d i) (cost i)) :
    childCover t V (fun x y b => ∃ i ∈ A, d i x y b) (fun f => ∑ i ∈ A, cost i f) := by
  induction A using Finset.induction_on with
  | empty => exact childCover.empty (by simp only [notMem_empty,false_and,exists_false,not_false_eq_true,implies_true]) (fun _ _ => by rw [sum_empty])
  | @insert a A ha ih =>
    have rest := ih fun i hi => each i (mem_insert_of_mem hi)
    refine ((each a (mem_insert_self _ _)).add rest).weaken ?_ ?_
    · rintro x y b ⟨i,hi,p⟩
      rcases mem_insert.mp hi with eq|h
      · exact .inl (eq ▸ p)
      exact .inr ⟨i,h,p⟩
    intro f _
    rw [sum_insert ha]

#print axioms childCover.collect
#print axioms childCover.single
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
