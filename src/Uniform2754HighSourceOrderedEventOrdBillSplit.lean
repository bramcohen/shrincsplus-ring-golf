import Uniform2754HighSourceOrderedEventOrdBillMatch

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Bill
variable {D : ℕ} (I : Invoice D) (p : Phase) (q m : ℕ)

def left (r i : ℕ) :=
  let S := Marker.filterDays (mask i) p
  I.miss.units S [0,1,2,3] * markerWord S r I.rates *
    vector r (I.rates.length+16+1) (reverseTail I.rates.length 16 I.tail)

def right (b : Bool) (r c i : ℕ) :=
  vector r 17 (side b (I.data p q m c (mask i)))

theorem split (b : Bool) (r c i : ℕ) :
    left I p r i * right I p q m b r c i =
      combined I.rates.length (I.data p q m c (mask i)) b r := by
  simp only [left,right,combined,product,Invoice.data,input,vector_eq]
  rw [mul_right_comm]

theorem match_of_parts (A : Page) (hb : A.radix = I.B)
    (hd : A.degree = I.rates.length+16)
    (hl : ∀ i < 16, ∀ r, r = 1 ∨ r = I.B → A.left r i = left I p r i)
    (hr : ∀ c ≤ 16, ∀ i < 16, ∀ b, ∀ r, r = 1 ∨ r = I.B →
      A.right b r c i = right I p q m b r c i) :
    Match A I p q m := by
  refine ⟨hb,hd,?_⟩
  intro c hc i hi b r h
  rw [hl i hi r h,hr c hc i hi b r h,split]

#print axioms match_of_parts
end Packed.Markers.Bill
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
