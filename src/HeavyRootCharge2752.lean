import HeavyRootBook2752
import HeavyPaidColumn2752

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
open Donor.Codes
open _root_.Uniform2752.Heavy.Middle.Contact (bits)
variable (y : History l f) (T : Finset (↥B × Orders l f)) (F G : ℚ)

def tapeMass (i : ↥T) := ∏ u, μ k S u (i.val.1.val.1 u)

def frontCost (i : ↥T) := amount c i.val.1.val.2.2

def ordinaryCost :=
  (∏ r ∈ before j a (masks k l x f y), unitRate v r) *
  (∏ r ∈ afterSet j a (masks k l x f y), unitRate v r)

inductive Charged : Prop where
  | by_table {X C : Type} [Fintype X] [DecidableEq X]
      (tab : Table X C (plan v k l f) N.val G) (P : ↥T → C → Prop) (near : Bool)
      (first : (1/2:ℚ)^near.toNat * tab.first.root.H * (G/2048)^N.val = F)
      (other : tab.product = ordinaryCost k j l x f a v y)
      (marker : ∀ i, frontCost k l N f B c T i ≤ score tab.scheme (P i) tab.first)
      (paid : ∀ i, ∀ m ∈ tab.pre ++ tab.post, 1 ≤ score tab.scheme (P i) m)
      (records : ∀ cs ∈ Donor.Codes.choices tab.scheme (tab.pre ++ tab.first :: tab.post).reverse,
        (passing univ P cs).Nonempty →
          Recorded tab.scheme tab.E tab.b tab.e tab.R
            (bits (plan v k l f) * ((1/2:ℚ)^near.toNat / 2^(lengthRead l f (Reference.word k x) y)))
            univ P (tapeMass k l N f B S T) (Fin q) cs)

theorem by_table (ok : Charged k j l N x f a v B c S y T F G) :
    (∑ i ∈ T, weight k l N f B c S i) ≤ F * ordinaryCost k j l x f a v y *
      (∏ z, (plan v k l f z).rate) / 2^(lengthRead l f (Reference.word k x) y) := by
  cases ok with
  | by_table tab P near first other marker paid records =>
    have le := tab.charge univ P (tapeMass k l N f B S T) (frontCost k l N f B c T)
      (Fin q) (lengthRead l f (Reference.word k x) y) ((1/2:ℚ)^near.toNat) (by positivity)
      (fun i _ => prod_nonneg fun u _ => by unfold μ; positivity)
      (fun i _ => marker i) (fun i _ => paid i) records
    rw [first,other] at le
    rw [← sum_coe_sort T (weight k l N f B c S)]
    exact le
end Paid

end MarkerTerms

#print axioms MarkerTerms.Paid.by_table
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
