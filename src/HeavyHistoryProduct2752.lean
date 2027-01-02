import HeavyHistoryEntry2752
import HeavyMeetingWeight2752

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

variable (v : Data) (k : Fin 3) (j : ℕ) (l : Fin 11 → Entry)
  (f a : Fin 11 → Option (Fin 4)) (b : Fin 11 → Read.Word)

abbrev History := ∀ z, Sample z (l z) (f z)

def plan : _root_.Uniform2752.Heavy.Middle.Contact.Plan :=
  fun z => block v k z (l z) (f z)

def price (x : History l f) :=
  ∏ z, fee v k j z (l z) (f z) (a z) (b z) (x z)

def lengthRead (x : History l f) := ∑ z, Meeting.readTotal (b z) (x z).2

def total := ∏ z, bill (exactData v) k j z (l z) (f z) (a z)

theorem price_nn (x : History l f) : 0 ≤ price v k j l f a b x :=
  prod_nonneg fun z _ => fee_nn ..

theorem total_eq :
    (∑ x : History l f, price v k j l f a b x * ∏ z, (plan v k l f z).cost) =
      total v k j l f a := by
  let g := fun z (x : Sample z (l z) (f z)) =>
    fee v k j z (l z) (f z) (a z) (b z) x * (block v k z (l z) (f z)).cost
  calc
    _ = ∑ x : History l f, ∏ z, g z (x z) := by
      refine sum_congr rfl fun x _ => ?_
      simp only [g,prod_mul_distrib,price,plan]
    _ = ∏ z, ∑ x, g z x := (Fintype.prod_sum g).symm
    _ = _ := prod_congr rfl fun z _ => entry v k j z (l z) (f z) (a z) (b z)

#print axioms price_nn
#print axioms total_eq
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
