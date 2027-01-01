import HeavyTieInstall2752
import Uniform2752InteriorBandRankEnumeration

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

namespace Menus
open Donor Donor.Codes BandSites
variable {X : Type} [Fintype X] [DecidableEq X]
namespace Book
open Contacts.RootElim
variable (B : Book X)

namespace Sequence

theorem pack_lt {a b i j n : ℕ} (lt : a < b) (hi : i < n) :
    a*n+i < b*n+j := by
  have e := Nat.mul_le_mul_right n (show a+1 ≤ b from lt)
  rw [Nat.add_mul,one_mul] at e
  omega

theorem unpack_eq {a b i j n : ℕ} (hi : i < n) (hj : j < n)
    (eq : a*n+i = b*n+j) : a = b ∧ i = j := by
  rcases lt_trichotomy a b with l|e|g
  · exact False.elim ((pack_lt l hi).ne eq)
  · subst b
    exact ⟨rfl,Nat.add_left_cancel eq⟩
  exact False.elim ((pack_lt g hj).ne eq.symm)

def serial (score : X → ℕ) (x : X) :=
  score x * (Fintype.card X + 1) + (Fintype.equivFin X x).val

theorem serial_lt (score : X → ℕ) (x y : X) (lt : score x < score y) :
    serial score x < serial score y := pack_lt lt (by omega)

theorem serial_inj (score : X → ℕ) : Function.Injective (serial score) := by
  intro x y e
  unfold serial at e
  have h := (unpack_eq (by omega) (by omega) e).2
  exact (Fintype.equivFin X).injective (Fin.ext h)

theorem sorted (S : Finset X) (score : X → ℕ) :
    ∃ e : Fin S.card ≃ ↥S, Monotone fun i => score (e i).val := by
  obtain ⟨e,lt⟩ := Contacts.Labels.increasing S (serial score) (serial_inj score).injOn
  refine ⟨e,?_⟩
  intro i j le
  exact le_of_not_gt fun h => (lt.monotone le).not_gt (serial_lt score _ _ h)

end Sequence

end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Sequence.pack_lt
#print axioms MarkerTerms.Menus.Book.Sequence.unpack_eq
#print axioms MarkerTerms.Menus.Book.Sequence.serial_lt
#print axioms MarkerTerms.Menus.Book.Sequence.serial_inj
#print axioms MarkerTerms.Menus.Book.Sequence.sorted
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
