import Uniform2754SmallPinFailure
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.PinWindow
open Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 26000
set_option Elab.async false
open scoped Classical
variable {k : Fin 3} {n j t s : ℕ} {r : Ticket} {A : Bucket n} {v : Names n}
def winner (k : Fin 3) (A : Bucket n) (r : Ticket) (t : ℕ) : Option (Fin n) :=
  let candidates := Finset.univ.filter (supplies k A r t)
  if h : candidates.Nonempty then some (candidates.min' h) else none

theorem assigned {i : Fin n} (e : winner k A r t = some i) : supplies k A r t i := by
  unfold winner at e
  dsimp only at e
  split at e
  · rename_i m
    cases Option.some.inj e
    exact (Finset.mem_filter.mp (Finset.min'_mem _ m)).2
  contradiction

theorem vacant : winner k A r t = none ↔
    ¬Direct (Event.tapes k A) (Event.path k r) (Event.digits ∘ A) (Event.digits r) t := by
  rw [directIff]
  unfold winner
  dsimp only
  split
  · rename_i h
    obtain ⟨x,hx⟩ := h
    have e : ∃ i, supplies k A r t i := ⟨x,(Finset.mem_filter.mp hx).2⟩
    simp [e]
  · rename_i h
    have e : ¬∃ i, supplies k A r t i := by
      rintro ⟨x,hx⟩
      exact h ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩
    exact iff_of_true rfl e

theorem repair (pin : pins j k A r v) (tt : t < 44) (empty : winner k A r t = none) :
    Joined (Event.tapes k A) (45-t) (t+1) (Sibling (Event.path k r) t) ∧
    ¬Visited (Event.tapes k A) (t+1) (Sibling (Event.path k r) t) := by
  have nod := vacant.mp empty
  exact ⟨(pin.1.1.1.1 t tt).resolve_right (fun h => nod (Or.inr h)),fun h => nod (Or.inl h)⟩

theorem shared {i : Fin n} (e : winner k A r t = some i) (last : winner k A r s = some i)
    (lt : t < s) (sm : s ≤ t+9) :
    (∀ x, t ≤ x → x ≤ s → (Event.path k (A i)).site x=(Event.path k r).site x) ∧
    (∀ x, t ≤ x → x < s → winner k A r x = some i → Event.digits r x ≤ Event.digits (A i) x) := by
  obtain ⟨a,b⟩ := interval (assigned e) (assigned last) lt sm
  exact ⟨a,fun x l u h => b x l u (assigned h)⟩
#print axioms repair
#print axioms shared
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.PinWindow
