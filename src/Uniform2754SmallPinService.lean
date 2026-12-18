import Uniform2754SmallPinAssignment
import Uniform2754SmallPinNine
import Uniform2754SmallPinPrior
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.PinWindow
open Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 26000
set_option Elab.async false
open Repair
variable {k : Fin 3} {n j h : ℕ} {r : Ticket} {A : Bucket n} {i : Fin n} {e : Token}

/-- A nonright marker is unavailable except for one extreme, ranked case. -/
theorem service (tok : e ∈ tokens) (left : e.2 < 2^e.1)
    (mark : At k j r e (A i)) (small : h ≤ 8)
    (use : supplies k A r (j+1+h) i) :
    e.1=9 ∧ (e.2:ℤ) < size (8-h) ∧
    (firstFrame k r j).atSite h ((Event.path k r).site (j+1+h)) (2*size h-1) ∧
    (Event.path k (A i)).site (j+1+h+1) ≠ Sibling (Event.path k r) (j+1+h) ∧
    Event.digits r (j+1+h) ≤ Event.digits (A i) (j+1+h) := by
  have depth := ((mem_tokens _).mp tok).1
  have lt : (e.2:ℤ) < size e.1 := by unfold size;exact_mod_cast left
  have x := mark.2.2
  have start := initial k r j
  have get (b : Bool) (eq : step ((Event.path k (A i)).site (j+1+h)) b =
      Sibling (Event.path k r) (j+1+h)) :
      e.1=9 ∧ (e.2:ℤ) < size (8-h) ∧
      (firstFrame k r j).atSite h ((Event.path k r).site (j+1+h)) (2*size h-1) ∧
      (firstFrame k r j).turnBit ((Event.path k (A i)).dir (j+1+h)) = true ∧
      (firstFrame k r j).turnBit b = false := by
    unfold Sibling at eq
    by_cases l : e.1 ≤ h
    · exact False.elim (noChannel start x (by omega) lt l small _ _ eq)
    by_cases d : e.1 ≤ 8
    · exact False.elim (priorAny start x (by omega) lt.le (by omega) d _ _ eq)
    exact ⟨by omega,priorNine start x (by omega) lt.le (by omega) (by omega) _ _ eq⟩
  have ne : (Event.path k (A i)).site (j+1+h+1) ≠ Sibling (Event.path k r) (j+1+h) := by
    rw [Path.follows]
    intro eq
    obtain ⟨_,_,_,a,b⟩ := get _ eq
    simp [a] at b
  obtain ⟨d,le⟩ := Or.resolve_left use ne
  obtain ⟨a,b,c,_⟩ := get _ d
  exact ⟨a,b,c,ne,le⟩
#print axioms service
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.PinWindow
