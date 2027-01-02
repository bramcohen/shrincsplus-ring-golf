import HeavyRootCharge2752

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

variable (s : Source q) (l : Timeline) (N : Fin 5) (d : Fin N.val → ↥shifts)
  (x : Core k) (f a : Setting) (v : Data)
variable (B : Finset (Index k l N q)) (h : ↥B → Reference q k j l f)
  (c : List Arc → ℕ) (S : Finset (Fin q))
variable (F G : ℚ)

def Tables :=
  ∀ y : History l f,
    let T := rows k j s l N d x f B h y
    T.Nonempty → ∀ t : ↥T → Trials (Fin q),
      (∀ i : ↥T, Realized k j s l N d x f v i.val.1.val (h i.val.1) i.val.2 y (t i)) →
      Charged k j l N x f a v B c S y T F G

theorem physical_of_tables (ok : Tables k j s l N d x f a v B h c S F G) :
    Physical k j s l N d x f a v B h c S F := by
  intro y
  dsimp only
  intro live t ht
  exact by_table k j l N x f a v B c S y _ F G (ok y live t ht)

theorem column_of_tables (H : ∀ u : ↥B, Refers k j l N x f u.val (h u))
    (gate : ∀ A r, s.gate j A r → Meeting.blocked k A r j)
    (nn : 0 ≤ F) (ok : Tables k j s l N d x f a v B h c S F G) :
    ColumnBound s k j l c N d x S v f a (Reference.word k x) B (fun u => (h u).listing) F :=
  column k j s l N d x f a v B h c S F H gate nn
    (physical_of_tables k j s l N d x f a v B h c S F G ok)
end Paid

end MarkerTerms

#print axioms MarkerTerms.Paid.physical_of_tables
#print axioms MarkerTerms.Paid.column_of_tables
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
