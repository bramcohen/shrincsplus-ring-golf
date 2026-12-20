import Uniform2754HighSourceOrderedEventOrdBillSplit
import Uniform2754HighSourceOrderedEventOrdBillVector

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Bill
variable {D : ℕ} (I : Invoice D) (p : Phase) (q m : ℕ)

def weight (b : Bool) (c i : ℕ) :=
  let s := priceSides p q m c I.F I.fees (mask i)
  if b then s.plus else s.minus

theorem right_eq (r c i : ℕ) (b : Bool) :
    column I.R (I.words c (mask i)) r b (weight I p q m b c i) =
      right I p q m b r c i := by
  rw [column_eq]
  cases b <;> simp [right,weight,side,Invoice.data,input,Sides.lower,Sides.upper]

def X (r i : ℕ) :=
  let S := Marker.filterDays (mask i) p
  I.miss.units S [0,1,2,3] * markerWord S r I.rates

def page :=
  pricePage I.rates.length I.R I.B (X I p) I.tail (fun c i => I.words c (mask i))
    (weight I p q m)

theorem page_match : Match (page I p q m) I p q m := by
  apply match_of_parts _ _ _ _ _ rfl rfl
  · intro i _ r _
    simp only [page,pricePage,extend_eq,left,X]
  intro c _ i _ b r _
  exact right_eq I p q m r c i b

#print axioms page_match
end Packed.Markers.Bill
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
