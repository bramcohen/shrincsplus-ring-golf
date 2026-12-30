import HeavyCarryFibre2752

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

theorem same_names (p w : ↥T) (hp : p ∈ J) (hw : w ∈ J) (e : names p = names w) :
    (h p.val.1).listing.names p.val.2 = (h w.val.1).listing.names w.val.2 := by
  have old (i : ↥T) := trace k j (h i.val.1) i.val.2 x S y
    (data.ref i.val.1) (data.supported _ i.val.1.property) (data.trial i)
  refine names_eq k j _ _ _ _ (old p) (old w) (forced p hp w hw e) ?_
  intro z i
  exact (read.entry p hp z i).trans (by rw [e]; exact (read.entry w hw z i).symm)

theorem image_bit (p : ↥T) (hp : p ∈ J) (z : Fin 11) (a : Lane (l z) (f z))
    (b : Fin 4) (hb : b ∈ localBits z (l z) (f z) (Reference.word k x z) (y z) a)
    (u : Tape k) (hu : u ∈ imageAt k l N f B T J names (names p)
      ((h p.val.1).listing.names p.val.2 z a)) :
    (Target.Owners.path k u).dir (time z b) = bit (Reference.word k x z) ((y z).2 a) b := by
  obtain ⟨w,hw,e,rfl⟩ := from_image k l N f B T J names (names p) _ hu
  rw [same_names k j l N x f B h T S v y s d t J names pos data read forced p w hp hw e.symm]
  exact prescribed k j _ _ z (data.trial w) a b hb
end Carry

end Paid

end MarkerTerms

#print axioms MarkerTerms.Paid.Carry.same_names
#print axioms MarkerTerms.Paid.Carry.image_bit
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
