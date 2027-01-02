import Uniform2752InteriorParamCapacity
import Uniform2752InteriorBandSieveUpperRef

/-! The reference small-marker menu on the 75 physical pairs. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Contacts Paths Batch Contacts.Sieve.Large Bands
open Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29.Digest (Ticket)
open Uniform2752InteriorBandSieveUpperRef (smallLoop small)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000

def Legal (q m c k : ℕ) := m+k ≤ q ∧ (k = 0 ∨ 8*(k-1) < c)

theorem loopLegal (q rate m g c d fuel k num den : ℕ) (ok : Legal q m c k) :
    Legal q m c (smallLoop q rate m g c d fuel k num den).1 := by
  induction fuel generalizing k num den with
  | zero => exact ok
  | succ fuel ih =>
    rw [smallLoop]
    split
    · rename_i step
      dsimp only
      split
      · exact ok
      · exact ih _ _ _ ⟨step.2,.inr (by omega)⟩
    · exact ok

def trial (q rate : ℕ) (A : Finset Arc) :=
  small q rate A.card (firstBudget q A) (missing A).card

def menuAt (q rate : ℕ) (A : Finset Arc) : ℕ :=
  ((trial q rate A).map Prod.fst).getD 0

variable {k : Fin 3} {q : ℕ} {a : Bucket q} {r : Ticket}

theorem menuExact (lo : 4 ≤ q) (hi : q ≤ 28) (e : interiorD k q a r) (rate : ℕ) :
    let A := thinned k a r (deepDate k a r)
    ∃ tail, trial q rate A = some tail ∧ Legal q A.card (firstBudget q A) tail.1 ∧
      clipped (firstBudget q A) (menuAt q rate A) = tail.1 := by
  intro A
  obtain ⟨size,cap⟩ := menuRoom lo hi e
  have size' : A.card ≤ q := size
  have cap' : firstBudget q A ≤ 8*(q-A.card) := cap
  have yes : ∃ tail, trial q rate A = some tail ∧ Legal q A.card (firstBudget q A) tail.1 := by
    unfold trial small
    rw [if_neg (by omega)]
    exact ⟨_,rfl,loopLegal _ _ _ _ _ _ _ _ _ _ ⟨size',.inl rfl⟩⟩
  obtain ⟨tail,eq,legal⟩ := yes
  refine ⟨tail,eq,legal,?_⟩
  rw [menuAt,eq]
  exact clippedExact (by have := legal.1; omega) legal.2

theorem ticketJoint {f : Kernel}
    (checks : ∀ (k : Fin 3) (q : ℕ) (lo : 4 ≤ q) (hi : q ≤ 28),
      ∃ rate, ∀ c ∈ cases selected k q,
        Nonempty (SourceCheck (fromTickets k q lo hi (menuAt q rate)) c f))
    (price : 257 * exactSum f ≤ 572283269120) :
    Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 4271/2 := by
  refine integrated ?_ price
  intro k q lo hi
  obtain ⟨rate,ok⟩ := checks k q lo hi
  exact ⟨placement k,menuAt q rate,ok⟩

#print axioms loopLegal
#print axioms menuExact
#print axioms ticketJoint
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
