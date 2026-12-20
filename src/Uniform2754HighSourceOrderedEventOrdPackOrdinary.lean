import Uniform2754HighSourceOrderedEventOrdMarkerQuote

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed
open Marker

def ordinary : Marker.Block := ⟨[],⟨fun _ => 1,fun _ => zero_le_one,fun _ => le_rfl⟩⟩

def rule (q : ℕ) (fee : Fin 4 → ℚ) : Rule := ⟨none,fun _ => false,fee,q⟩

theorem ordinary_weight (f : Value) : ordinary.weight f = f (fun _ => false) 0 := by
  simp [ordinary,Block.weight,groupPrice,Fees.applyDays,Fees.day]

theorem ordinary_price (k : Fin 3) (b : Fin 11) (q : ℕ) (fee : Fin 4 → ℚ)
    (u v : ℕ → ℚ) (h : (ordinary.row none fee).Checked k b q 0 u v) :
    PriceOK k b q (rule q fee) u v := by
  refine ⟨⟨le_rfl,h.fees,h.nn,h.mono⟩,?_⟩
  intro c hc hq
  have he := h.rows c hc
  rw [Block.quote_eq _ _ _ _ _ _ _ _ _ (by decide),ordinary_weight] at he
  have ht : freeSlots none q 0 c = q := by simp [freeSlots,Nat.add_sub_of_le hq]
  have e : Marker.safe none (fun _ => false) = fun _ => false := by
    funext d
    simp [Marker.safe]
  simpa only [Marker.amount,ht,e,rule,Rule.plan] using he

#print axioms ordinary_price
end Packed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
