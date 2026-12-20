import Uniform2754HighSourceOrderedEventOrdBillIndex
import Uniform2754HighSourceOrderedEventOrdBillRow

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Bill
variable {D : ℕ} (A : Page) (I : Invoice D) (p : Phase) (q m : ℕ)

def side (b : Bool) : Input → ℕ → ℕ := if b then Input.plus else Input.minus

def combined (m : ℕ) (X : Input) (b : Bool) (r : ℕ) :=
  product m 16 X.x (side b X) (reverseTail m 16 X.tail) r

structure Match : Prop where
  base : A.radix = I.B
  degree : A.degree = I.rates.length+16
  equal : ∀ c ≤ 16, ∀ i < 16, ∀ b, ∀ r, r = 1 ∨ r = I.B →
    A.left r i * A.right b r c i =
      combined I.rates.length (I.data p q m c (mask i)) b r

theorem cap (h : Match A I p q m) {c : ℕ} (hc : c ≤ 16)
    (he : A.defects c = 0) (b : Bool) (S : Res) :
    let X := I.data p q m c S
    X.cap I.rates.length 16 (side b X) := by
  revert S
  apply all_masks
  intro i hi
  have hh := A.fits_at he hi b
  rw [h.equal c hc i hi b 1 (Or.inl rfl),h.base] at hh
  exact hh

theorem charge_eq (h : Match A I p q m) {c : ℕ} (hc : c ≤ 16) (b : Bool) :
    A.total c b = charges (I.data p q m c) I.rates.length (side b) := by
  rw [Page.total,Raw.acc_sum,charges,sum_masks,h.base,h.degree]
  apply sum_congr rfl
  intro i hi
  rw [h.equal c hc i (mem_range.mp hi) b I.B (Or.inr rfl)]
  rfl

#print axioms charge_eq
#print axioms cap
end Packed.Markers.Bill
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
