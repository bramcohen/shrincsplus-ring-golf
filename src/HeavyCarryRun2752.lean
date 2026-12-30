import HeavyCarryFixed2752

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
  (forced : ∀ p ∈ J, ∀ w ∈ J, names p = names w →
    (h p.val.1).forced = (h w.val.1).forced)
include data read forced

theorem interval (p : ↥T) (hp : p ∈ J) (i : Fin q) (lo hi : ℕ)
    (covered : ∀ r, lo ≤ r → r < hi →
      (∃ (z : Fin 11) (a : Lane (l z) (f z)) (b : Fin 4),
        (h p.val.1).listing.names p.val.2 z a = i ∧ time z b = r ∧
          b ∈ localBits z (l z) (f z) (Reference.word k x z) (y z) a) ∨
      (∃ c, ∀ u ∈ imageAt k l N f B T J names (names p) i, direction k u r = c)) :
    fixed k lo hi (imageAt k l N f B T J names (names p) i) := by
  intro a ha b hb r lr rh
  rcases covered r lr rh with ⟨z,u,w,rfl,rfl,hw⟩|⟨c,eq⟩
  · have e := image_bit k j l N x f B h T S v y s d t J names pos data read forced p hp z u w hw
    exact (e a ha).trans (e b hb).symm
  exact (eq a ha).trans (eq b hb).symm

omit data read forced in
theorem site (g : Fin m → Fin q) (i : Fin q) (r : ℕ) (a : Site)
    (agree : ∀ p ∈ J, names p = g → (Target.Owners.path k (tapes k l N f B T p i)).site r = a) :
    ∀ u ∈ imageAt k l N f B T J names g i, (Target.Owners.path k u).site r = a := by
  intro u hu
  obtain ⟨p,hp,eq,rfl⟩ := from_image k l N f B T J names g i hu
  exact agree p hp eq
end Carry

end Paid

end MarkerTerms

#print axioms MarkerTerms.Paid.Carry.interval
#print axioms MarkerTerms.Paid.Carry.site
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
