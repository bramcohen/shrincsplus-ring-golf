import Uniform2752InteriorParamLabels
import Uniform2752InteriorFoldNearX
import Uniform2752InteriorBandEndsProfile

/-! Fix near sharing at the first true oriented bit or at an arrival. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Contacts Paths Batch Contacts.Cover Contacts.Sieve.Large
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

variable {k : Fin 3} {q : ℕ} {a : Bucket q} {r : Ticket}

def firstTurn (w : Path) (j z f : ℕ) :=
  f ≤ z ∧ (∀ l < f, Near.ob w j l = false) ∧ Near.ob w j f = true

theorem turnCases (w : Path) (j z : ℕ) :
    (∃ f, firstTurn w j z f) ∨ ∀ l ≤ z, Near.ob w j l = false := by
  by_cases h : ∃ f, f ≤ z ∧ Near.ob w j f = true
  · obtain ⟨le,yes⟩ := Nat.find_spec h
    refine .inl ⟨Nat.find h,le,?_,yes⟩
    intro i hi
    cases e : Near.ob w j i with
    | false => rfl
    | true => exact (Nat.find_min h hi ⟨hi.le.trans le,e⟩).elim
  · refine .inr fun i hi => ?_
    cases e : Near.ob w j i with
    | false => rfl
    | true => exact (h ⟨i,hi,e⟩).elim

theorem sharedSlot {w : Path} {j z f : ℕ} {y : Site} (small : z < 6)
    (turn : firstTurn w j z f) (atY : (Near.frame w j).atSite z y (1024+2^z)) :
    y = siteD w (j+1+f) ∨ y = siteO w (j+1+f) ∨
      ∃ h, z = f+2+h ∧ Near.Entry (outer w (j+1+f)) h y := by
  obtain ⟨le,pre,hit⟩ := turn
  by_cases e : z = f
  · subst z
    exact .inl ((Near.near_D w j f (by omega) y atY).mpr ⟨pre,hit⟩)
  by_cases o : z = f+1
  · subst z
    exact .inr (.inl ((Near.near_O w j f (by omega) y atY).mpr ⟨pre,hit⟩))
  have eq : z = f+2+(z-(f+2)) := by omega
  refine .inr (.inr ⟨_,eq,?_⟩)
  rw [eq] at atY
  exact (Near.near_X w j f (z-(f+2)) (by omega) y atY).mpr ⟨pre,hit⟩

def endpoint (k : Fin 3) (a : Bucket q) (r : Ticket) (x : Arc) (l : Fin q) :=
  (Near.frame (Event.path k r) (deepDate k a r)).marker (Event.tapes k a)
    (deepDate k a r+1) x.1.val x.2.val l

theorem endpointCoord {x : Arc} {l : Fin q} (edge : Direct.near x)
    (hit : endpoint k a r x l) :
    (Near.frame (Event.path k r) (deepDate k a r)).atSite x.1.val
      ((Event.path k (a l)).site (deepDate k a r+1+x.1.val)) (1024+2^x.1.val) := by
  have h := hit.2.2
  unfold Direct.near at edge
  rw [edge,Nat.cast_pow,Nat.cast_ofNat] at h
  exact h

theorem endpointUnique (e : interiorD k q a r) {x y : Arc}
    (hx : x ∈ thinned k a r (deepDate k a r)) (hy : y ∈ thinned k a r (deepDate k a r))
    (a1 : Direct.near x) (a2 : Direct.near y) : x = y := by
  have valid := firstProfile (deepDate_spec k a r e).2.2
  exact Profile.alone valid.1 valid.2.1 (.inr rfl) hx hy a1 a2

#print axioms turnCases
#print axioms sharedSlot
#print axioms endpointCoord
#print axioms endpointUnique
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
