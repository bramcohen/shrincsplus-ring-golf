import Uniform2754HighSourceOrderedEventOrdIntegerFactor
import Uniform2754HighSourceOrderedEventOrdIntegerSum
import Uniform2754HighSourceOrderedEventOrdPackApply

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers

structure Invoice (D : ℕ) where
  miss : Miss D
  rates : List (Days4 D)
  fees : Fin 4 → ℕ
  F : ℕ
  t : ℕ
  R : ℕ
  words : Raw.Words
  tail : ℕ → ℕ
  Z : ℕ
  B : ℕ
  ceiling : ℕ → ℕ
  T : ℕ

namespace Invoice
variable {D : ℕ} (I : Invoice D) (p : Phase) (q m c : ℕ)

def data := input I.miss I.rates p I.t I.R I.words c
  (priceSides p q m c I.F I.fees) I.tail I.Z I.B

def size := denom D I.rates.length * (I.t * priceDen p q m c I.F) * I.Z

structure Check : Prop where
  plus : ∀ S, let A := I.data p q m c S; A.cap I.rates.length 16 A.plus
  minus : ∀ S, let A := I.data p q m c S; A.cap I.rates.length 16 A.minus
  price : charges (I.data p q m c) I.rates.length Input.plus * I.T ≤
    I.ceiling c * I.size p q m c + charges (I.data p q m c) I.rates.length Input.minus * I.T

theorem price (h : I.Check p q m c)
    (hd : 0 < D) (hf : 0 < I.F) (ht : 0 < I.t) (hz : 0 < I.Z) (hu : 0 < I.T) :
    (∑ S, (I.data p q m c S).price I.rates.length 16) ≤ (I.ceiling c:ℚ)/I.T := by
  have hs : 0 < I.size p q m c := by unfold size priceDen denom; positivity
  exact booked _ _ _ _ _ _ _ hs hu (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) h.price

#print axioms price
end Invoice
end Packed.Markers
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
