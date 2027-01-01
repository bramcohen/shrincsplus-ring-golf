import HeavyCarryMarker2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace MarkerTerms
open Contacts.Sieve.Large Contacts.Sieve.Small FirstCover

namespace Paid
open GuardPower.Exchange PhysicalRanks Target.Owners
variable {q : ℕ} (k : Fin 3) (j : ℕ)

namespace Carry
open _root_.Uniform2752.Spill (hits)

open Recovery
variable (l : Timeline) (N : Fin 5) (x : Core k)
variable (f : Setting) (B : Finset (Index k l N q)) (h : ↥B → Reference q k j l f)
  (T : Finset (↥B × Orders l f))
variable (S : Finset (Fin q)) (v : Data) (y : History l f)
  (s : Source q) (d : Fin N.val → ↥shifts) (t : ↥T → Trials (Fin q))
  {m : ℕ} (J : Finset ↥T) (names : ↥T → Fin m → Fin q)
variable {xs : List Arc} {ys : List Marker} (pos : Recovery.Positions l N f xs ys m)
  (data : Rows k j l N x f B h T S v y s d t)
  (read : Decodes k j l N f B h T J names pos)
  (blocks : ∀ z w : Fin 11, w < z → ∀ a i, pos.entry w a < pos.entry z i)
  (marked : ∀ z i, ∀ p ∈ J, ∀ w ∈ J,
    Donor.Log.pre (pos.entry z i).val (names p) = Donor.Log.pre (pos.entry z i).val (names w) →
    ∀ b : Fin 11, b < z → (h p.val.1).forced b = (h w.val.1).forced b)

variable (deny : Fin m → ↥T → Finset (Fin q)) (cut : Fin m → ℕ)

def Cases (r : Fin m) :=
  (deny r = (fun _ => ∅) ∧ cut r = 0) ∨
  (∃ a, r = pos.marker a ∧ deny r = refused k l N f B T names pos a ∧
    cut r = (earlierMarks l N f pos a).card) ∨
  (∃ z i, r = pos.entry z i ∧
    deny r = (fun p => excluded pos z i ((h p.val.1).listing.names p.val.2)) ∧
    cut r = (l z).fromState.1.val + (priorSlots pos z i).card)

include data read blocks marked in
theorem deductions (desc : ∀ r, Cases k j l N f B h T names pos deny cut r) :
    Donor.Log.Deductions J names deny cut := by
  constructor
  · intro r p hp w hw eq
    rcases desc r with ⟨zero,_⟩|⟨a,rfl,hm,_⟩|⟨z,i,rfl,ho,_⟩
    · rw [zero]
    · rw [hm]
      exact marker_local k l N f B T names pos a p w eq
    rw [ho]
    exact earlier_set k j l N x f B h T S v y s d t J names pos data read blocks marked
      z i p w hp hw eq
  · intro r p hp
    rcases desc r with ⟨zero,_⟩|⟨a,rfl,hm,_⟩|⟨z,i,rfl,ho,_⟩
    · simp [zero]
    · rw [hm]
      exact marker_fresh k j l N f B h T J names pos read a p hp
    rw [ho,← read.entry p hp z i]
    exact fresh_name pos z i _
  intro r p hp
  rcases desc r with ⟨_,zero⟩|⟨a,rfl,hm,sz⟩|⟨z,i,rfl,ho,sz⟩
  · rw [zero]; exact Nat.zero_le _
  · rw [hm,sz,marker_count k j l N f B h T J names pos read a p hp]
  rw [ho,sz,count]
end Carry

end Paid

end MarkerTerms

#print axioms MarkerTerms.Paid.Carry.deductions
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
