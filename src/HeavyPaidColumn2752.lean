import HeavyPaidTerms2752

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
variable (F : ℚ)

def Physical :=
  ∀ y : History l f,
    let T := rows k j s l N d x f B h y
    T.Nonempty → ∀ t : ↥T → Trials (Fin q),
      (∀ i : ↥T, Realized k j s l N d x f v i.val.1.val (h i.val.1) i.val.2 y (t i)) →
      (∑ i ∈ T, weight k l N f B c S i) ≤ F *
        ((∏ r ∈ before j a (masks k l x f y), unitRate v r) *
         (∏ r ∈ afterSet j a (masks k l x f y), unitRate v r)) *
        (∏ z, (plan v k l f z).rate) / 2^(lengthRead l f (Reference.word k x) y)

theorem column (H : ∀ u : ↥B, Refers k j l N x f u.val (h u))
    (gate : ∀ A r, s.gate j A r → Meeting.blocked k A r j)
    (nn : 0 ≤ F) (bound : Physical k j s l N d x f a v B h c S F) :
    ColumnBound s k j l c N d x S v f a (Reference.word k x) B (fun u => (h u).listing) F := by
  intro y
  rw [sum_eq]
  by_cases live : (rows k j s l N d x f B h y).Nonempty
  · rw [nonempty_price k j s l N d x f a v B h H gate y live]
    have ex := fun i : ↥(rows k j s l N d x f B h y) =>
      witness k j s l N d x f v B h H y i.val i.property
    choose t ht using ex
    exact bound y live t ht
  rw [not_nonempty_iff_eq_empty.mp live,sum_empty]
  exact div_nonneg (mul_nonneg (mul_nonneg nn (price_nn ..))
    (prod_nonneg fun z _ => by unfold _root_.Uniform2752.Heavy.Middle.Contact.Block.rate; positivity))
    (by positivity)
end Paid

end MarkerTerms

#print axioms MarkerTerms.Paid.column
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
