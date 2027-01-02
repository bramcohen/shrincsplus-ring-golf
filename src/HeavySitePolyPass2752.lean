import HeavySiteWitness2752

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

namespace Witness
open Donor.Codes
variable {X C : Type} [Fintype X] [DecidableEq X] (s : Scheme X C) (m : Menu s) (P : C → Prop)
  (a : Bucket q) (r : Ticket) (free : Setting) (t : ℕ)

open Contacts.Sieve.Later Contacts.Sieve.Columns.Fanout Uniform2752InteriorBandTariff

def directVisit := Visited (Event.tapes k a) t (Cover.siteD (Event.path k r) t)
def outerVisit := Visited (Event.tapes k a) (t+1) (Cover.siteO (Event.path k r) t)

def familyAt (key : X → Key) (S seen : Finset X) (K : Uniform2752InteriorBandTariff.Consts)
    (c : ℕ) (size : ℕ) :=
  (family key S (polynomial K size c)).filter (fun U => U ⊆ seen)

theorem poly_pass (paid : t ∈ dates j free (Meeting.actual k a r))
    (reg : Event.regular k a r) (ht : t < 36)
    (nD : ¬ directVisit k a r t) (nO : ¬ outerVisit k a r t)
    (frame : FrameOf) (outer : frame.site = Cover.outer (Event.path k r) t)
    {z u d : ℕ} (vz : Wave.valid q z) (book : Wave.Cyclic.Book q z u d)
    (key : X → Key) (S : Finset X) (validAt : ∀ x ∈ S, Grid.valid (key x))
    (inj : Set.InjOn key S) (seen : Finset X) (sub : seen ⊆ S)
    (all : Grid.occupied frame (Event.tapes k a) t ⊆ seen.image key)
    (K : Uniform2752InteriorBandTariff.Consts) (hu : 0 < K.weight)
    (check : Contacts.Sieve.Later.Words.complete K q ((Wave.coverage q z u d).getD t 0) = true)
    (g : Finset X → C)
    (pack : let c := (Wave.coverage q z u d).getD t 0
            let T := familyAt key S seen K c q
            Set.InjOn g T ∧ ∀ U ∈ T, g U ∈ m.picks ∧ P (g U) ∧
              Contacts.Sieve.Later.coeff K.weight (polynomial K q c) (shape key U) ≤ s.wt (g U)) :
    1 ≤ score s P m := by
  have h := Cover.paid_ordinary (Event.tapes k a) (Event.path k r) (Event.digits ∘ a)
    (Event.digits r) t ht (reg.1 t (by omega)) (unresolved k j a r free paid)
    nD nO frame outer vz book key S validAt inj seen sub all K hu check
  dsimp only at pack h
  exact score_many s m P _ _ g pack.1 pack.2 h
end Witness

end Paid

end MarkerTerms

#print axioms MarkerTerms.Paid.Witness.poly_pass
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
