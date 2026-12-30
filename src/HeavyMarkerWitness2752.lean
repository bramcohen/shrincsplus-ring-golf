import HeavyMarkerToll2752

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

open GuardPower.Exchange PhysicalRanks Target.Owners
variable {q : ℕ} (s : Source q) (k : Fin 3) (j e : ℕ) (b : Bool) (l : Timeline)
  (D : Finset (List Arc)) (n c : List Arc → ℕ)
  (N : Fin 5) (d : Fin N.val → ↥shifts) (x : Core k)
variable (f : Setting) (u : Index k l N q)

def Refers (h : Reference q k j l f) := h.OnTapes u.1 x

theorem reference_of_live (S : Finset (Fin q)) (F : Fin 11 → Finset (Fin q))
    (pos : 0 < priceAt s k j l c N d x S u)
    (hf : ∀ a r, allowed (physical k q) a r → physicalPath k a r j = l →
      (Reentry.draw k r).1 = x → (∀ i, (Reentry.draw k (a i)).1 = (u.1 i).1) →
      ∀ z, Meeting.Forced k a r z (f z) (F z)) :
    ∃ h : Reference q k j l f, Refers k j l N x f u h ∧ h.forced = F := by
  obtain ⟨p,v,hv,_,ok,eq,_⟩ := exists_trial s k j l c N d x S u pos
  have ha := (mem_filter.mp hv).2.1
  have target : (Reentry.draw k (unpack q v).2).1 = x := congrFun ha (.inl ())
  have helpers : ∀ i, (Reentry.draw k ((unpack q v).1 i)).1 = (u.1 i).1 :=
    fun i => congrFun ha (.inr i)
  exact ⟨⟨_,_,ok,eq,F,hf _ _ ok eq target helpers⟩,⟨helpers,target⟩,rfl⟩

theorem normal_reference (S : Finset (Fin q)) (pos : 0 < priceAt s k j l c N d x S u) :
    ∃ h : Reference q k j l empty, Refers k j l N x empty u h ∧ h.forced = fun _ => ∅ :=
  reference_of_live s k j l c N d x empty u S (fun _ => ∅) pos
    (fun a r _ _ _ _ z => Meeting.no_force k a r z)

end MarkerTerms

#print axioms MarkerTerms.reference_of_live
#print axioms MarkerTerms.normal_reference
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
