import HeavyMarkerOrders2752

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

open _root_.Uniform2752.Heavy.Middle.Contact (charge)

variable (S : Finset (Fin q)) (v : Data) (f a : Setting) (w : Fin 11 → Read.Word)
  (B : Finset (Index k l N q)) (o : ↥B → Listing l f q)

def priorWeight (u : Index k l N q) := (∏ i, μ k S i (u.1 i)) * amount c u.2.2

def coeff (i : ↥B × Orders l f) (y : History l f) :=
  entryCoeff l f w k i.1.val.1 (o i.1) (validAt s k j l N d x i.1.val)
    (priorWeight k l c N S i.1.val) i.2 y

def ColumnBound (F : ℚ) := ∀ y, (∑ i, coeff s k j l c N d x S f w B o i y) ≤
  F * price v k j l f a w y * (∏ z, (plan v k l f z).rate) / 2^(lengthRead l f w y)

theorem group (h : ∀ z, compulsory (f z) ≤ (l z).count.val)
    (F : ℚ) (column : ColumnBound s k j l c N d x S v f a w B o F) :
    GroupBound v k j l f a (∑ u ∈ B, priceAt s k j l c N d x S u) F := by
  let C := coeff s k j l c N d x S f w B o
  let m := fun i => ∑ y, C i y * charge (plan v k l f) (lengthRead l f w y)
  refine GroupBound.of_rows w m C ?_ (fun _ => rfl) column
  rw [Fintype.sum_prod_type,← sum_coe_sort B (priceAt s k j l c N d x S)]
  change (∑ u : ↥B, priceAt s k j l c N d x S u.val) ≤ _
  refine sum_le_sum fun u _ => ?_
  have pos : 0 ≤ priorWeight k l c N S u.val :=
    mul_nonneg (prod_nonneg fun _ _ => by unfold μ; positivity) (amount_nn _ _)
  exact row_le l f w v k u.val.1 (o u) (validAt s k j l N d x u.val) h _ pos

end MarkerTerms

#print axioms MarkerTerms.group
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
