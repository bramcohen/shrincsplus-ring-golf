import Uniform2754CallsOwner
namespace Uniform2754.Calls.Wire.Opening
open Alias29.Shortage (Ans merkleNodeOf)
noncomputable section
set_option maxHeartbeats 450000
set_option maxRecDepth 4800
set_option exponentiation.threshold 600
variable {m : ℕ} (h : Packet → Ans)

def lookup (r : Ring) : Label := labelOf (h ⟨r.packet,r.bound⟩)
def continueAt (p : Position) (j : Fin 2) (i : Fin 256) : Fin 8 → Label → Label
  | ⟨0,_⟩, x => x
  | ⟨d+1,b⟩, x => continueAt p j i ⟨d,by omega⟩
      (lookup h (unary p j i ⟨d,by omega⟩ x))
termination_by d _ => d.val
def intact (a : Column m 7) := ∀ d : Fin 7, Function.Injective (merkleNodeOf ∘ a d.succ)
def clear (a : Column m 7) := Function.Injective (merkleNodeOf ∘ a 0)
def sound (a : Column m 7) := intact a ∧ clear a

theorem disclose (s : Site m) (a : Fin m) (u : intact (s.read h)) (d : Fin 8) :
    continueAt h s.p s.j s.i d (labelOf (s.read h d a)) = labelOf (s.read h 0 a) := by
  rcases d with ⟨d,b⟩
  induction d with
  | zero => rw [continueAt];rfl
  | succ d ih =>
    rw [continueAt]
    have e : lookup h (unary s.p s.j s.i ⟨d,by omega⟩
        (labelOf (s.read h ⟨d+1,b⟩ a))) = labelOf (s.read h ⟨d,by omega⟩ a) :=
      congrArg labelOf (s.unary_answer h u ⟨d,by omega⟩ a).symm
    rw [e]
    exact ih (by omega)

def rebuild (r : Ring) := continueAt h r.p r.row r.site 7 (lookup h r)
theorem replay (s : Site m) (a : Fin m) (u : intact (s.read h)) :
    rebuild h (s.pair a) = labelOf (s.read h 0 a) := by
  have e := disclose h s a u (Fin.last 7)
  rw [s.pair_answer] at e
  obtain ⟨b,c,d⟩ := s.fixed a
  rw [rebuild,b,c,d]
  exact e
#print axioms disclose
#print axioms replay
end
end Uniform2754.Calls.Wire.Opening
