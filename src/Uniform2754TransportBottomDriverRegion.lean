import Uniform2754TransportBottomDriverBudget
namespace Uniform2754.Compiler.Tape
open ShrincsGolf
open Uniform2754.Menu (Label Half)
open Uniform2754.Menu.Transport
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option exponentiation.threshold 550
variable {K : Type} (w : Layout K) (E : K × Coord → Finset Label) (r : K × Coord → Bool)

theorem candidate_port (f : Field) (x : Label) (h : (w.candidate E r f x).isSome) :
    ∃ p, w.field p = f := by
  by_contra miss
  have he : w.operandIndex f = none := by simp [operandIndex,Function.extend,miss]
  simp [candidate,he] at h

theorem pair_target {p i b} (x y : Label) (h : ∃ t, w.field t = .child p i b) :
    ∃ o, middle o ∧ place (.half p i x y) = place (w.read o) := by
  obtain ⟨t,h⟩ := h
  cases t <;> simp [field] at h
  rename_i k z c
  exact ⟨.pair k z (0,0),trivial,by rw [←h.1,←h.2.1]; rfl⟩

theorem points (t : Read Label) (h : (w.classify E r t).isSome) :
    ∃ o, middle o ∧ place t = place (w.read o) := by
  cases t with
  | unary p j i d x =>
    obtain ⟨f,eq⟩ := candidate_port w E r (.step p j i d) x h
    cases f <;> simp [field] at eq
    · rename_i k b c e
      obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
      exact ⟨.q k b c e 0,trivial,rfl⟩
    · rename_i k b e
      obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
      exact ⟨.h k b e (0,0),trivial,rfl⟩
  | half p i x y =>
    rw [classify] at h
    cases e : w.candidate E r (.child p i false) x with
    | none =>
      rw [e] at h
      exact pair_target w x y (candidate_port w E r (.child p i true) y h)
    | some z =>
      exact pair_target w x y (candidate_port w E r (.child p i false) x (by simp [e]))
  | _ => contradiction

theorem region (q : Query) (h : (w.firstOperand E r (addr q)).isSome) : selectedRegion w q := by
  unfold firstOperand RequestView.parse at h
  split at h
  · rename_i e
    obtain ⟨o,mid,p⟩ := points w E r _ h
    obtain ⟨b,v,t,eq,he⟩ := e.choose_spec
    rw [he] at p
    exact ⟨o,mid,b,v,t,eq,by cases t <;> exact p⟩
  contradiction

theorem silent : ¬(w.firstOperand E r (2^512)).isSome := by
  unfold firstOperand RequestView.parse
  split
  · rename_i e
    obtain ⟨t,b,v,y,eq,_⟩ := e
    have lt : packet b v y < 2^512 := by
      cases y <;> first | exact Calls.Wire.Ring.bound _ | exact Calls.Wire.Root.bound _
    exact (lt_irrefl _ (eq.symm ▸ lt)).elim
  simp [classify]

#print axioms region
end
end Uniform2754.Compiler.Tape

