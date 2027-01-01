import HeavyCarryDeductions2752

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

  (read : Decodes k j l N f B h T J names pos)
open NearArc

theorem decode_near {xs : List Arc} {ys : List Marker} {u : Term q} {m : ℕ}
    (e : Enumerated xs) (tag : nearTag xs = m+1) (a : Fin xs.length)
    (na : Contacts.Sieve.Large.Direct.near (xs.get a))
    (g : Pick xs ys → Fin q) (code : encodes xs ys g u) (i : Fin q)
    (marked : Named u m i) : i = g (.inl a) := by
  obtain ⟨inj,rfl,hh⟩ := code
  have age := near_age e (List.get_mem xs a) na
  let z : Term q := ⟨xs,ys,inj⟩
  have here : Named z m (g (.inl a)) := ⟨a,na,by omega,hh _⟩
  exact (NearArc.name z e tag).unique marked here

include read in
theorem forced_labels (u : Fin 11) (d0 : ℕ) (a : Fin xs.length)
    (e : Enumerated xs) (tag : nearTag xs = d0+1)
    (na : Contacts.Sieve.Large.Direct.near (xs.get a))
    (form : ∀ p ∈ J, ∃ i, Named p.val.1.val.2.2 d0 i ∧
      (h p.val.1).forced = singletonAt i u) :
    ∀ p ∈ J, (h p.val.1).forced = singletonAt (names p (pos.marker (.inl a))) u := by
  intro p hp
  obtain ⟨i,hi,eq⟩ := form p hp
  have he : i = names p (pos.marker (.inl a)) :=
    decode_near e tag a na _ (read.marker p hp) i hi
  rw [eq,he]
end Carry

end Paid

end MarkerTerms

#print axioms MarkerTerms.Paid.Carry.decode_near
#print axioms MarkerTerms.Paid.Carry.forced_labels
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
