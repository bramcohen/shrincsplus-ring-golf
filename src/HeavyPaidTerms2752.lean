import HeavyPaidRealize2752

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

def rows (y : History l f) :=
  univ.filter fun i : ↥B × Orders l f =>
    success l f (Reference.word k x) k i.1.val.1 (h i.1).listing
      (validAt s k j l N d x i.1.val) i.2 y

def weight (i : ↥B × Orders l f) := priorWeight k l c N S i.1.val

theorem sum_eq (y : History l f) :
    (∑ i, coeff s k j l c N d x S f (Reference.word k x) B (fun u => (h u).listing) i y) =
    ∑ i ∈ rows k j s l N d x f B h y, weight k l N f B c S i := by
  rw [rows,sum_filter]
  rfl

theorem nonempty_price (H : ∀ u : ↥B, Refers k j l N x f u.val (h u))
    (gate : ∀ A r, s.gate j A r → Meeting.blocked k A r j)
    (y : History l f) (live : (rows k j s l N d x f B h y).Nonempty) :
    price v k j l f a (Reference.word k x) y =
      (∏ t ∈ before j a (masks k l x f y), unitRate v t) *
      (∏ t ∈ afterSet j a (masks k l x f y), unitRate v t) := by
  obtain ⟨i,hi⟩ := live
  exact price_eq k j s l N d x f a v i.1.val (h i.1) i.2 y (H i.1) gate (mem_filter.mp hi).2

theorem witness (H : ∀ u : ↥B, Refers k j l N x f u.val (h u)) (y : History l f)
    (i : ↥B × Orders l f) (hi : i ∈ rows k j s l N d x f B h y) :
    ∃ t, Realized k j s l N d x f v i.1.val (h i.1) i.2 y t :=
  realizes k j s l N d x f v i.1.val (h i.1) i.2 y (H i.1) (mem_filter.mp hi).2
end Paid

end MarkerTerms

#print axioms MarkerTerms.Paid.sum_eq
#print axioms MarkerTerms.Paid.nonempty_price
#print axioms MarkerTerms.Paid.witness
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
