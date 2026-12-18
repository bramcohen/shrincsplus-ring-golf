import Uniform2754ImagesStateBill
import Uniform2754ImagesStateTreeCap
import Uniform2754ImagesStateLimit
namespace Uniform2754.Calls.Wire.Opening
open _root_.Uniform2754.Calls.Stream
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Alias29.Shortage (Node rsd)
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8500
set_option exponentiation.threshold 600
variable (w : Width) (p : Place) (x : Bases) (r : Request)
theorem billLimits (a : Table) (v : ℕ × Bool) (k : ℕ)
    (e : bill w p x r a = some (v,k)) :
    v.1 ≤ 722181 ∧ k ≤ cost (search w) := by
  obtain ⟨I,b,h,s⟩ := treeBound w p x a (levels w) 0
  obtain ⟨J,c,g,t⟩ := treeBound w p x a (levels w) 1
  unfold bill at e
  obtain ⟨⟨u,d,z⟩,q,m⟩ := Option.map_eq_some_iff.mp e
  have start : I (rootMachine w p x a).start.2.1 ∧ J (rootMachine w p x a).start.2.2 := ⟨b,c⟩
  obtain ⟨⟨l,f⟩,le,pos⟩ := servingInv (eqr (rsd 7)) (rootMachine w p x a).next
    r.good r.anyOffer (readUpper p a .offer) (alternatingInv h g)
    722181 14 (startCursor (capAt w (levels w))) (rootMachine w p x a).start
    u d z start q
  cases m
  refine ⟨le,?_⟩
  have left := s _ l
  have right := t _ f
  simp only [startCursor] at pos
  rw [←prices]
  exact (Nat.add_le_add (Nat.add_le_add (show d.position ≤ 2*capAt w (levels w) by omega)
    left) right).trans (by omega)
#print axioms billLimits
end
end Uniform2754.Calls.Wire.Opening
