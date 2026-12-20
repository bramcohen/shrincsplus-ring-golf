import Uniform2754HighSourceOrderedEventOrdBillFields
import Uniform2754HighSourceOrderedEventOrdIntegerChecked

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Bill.Fields
variable (a : Fields)

structure Valid : Prop where
  alpha : ∀ i < a.m, ∀ d < 4, a.alpha i d ≤ a.D
  miss : ∀ d < 4, a.miss d ≤ a.D
  fees : ∀ d < 4, a.fees d ≤ a.F

def rates (h : a.Valid) (i : Fin a.m) (d : Fin 4) : Units a.D where
  resolve := a.alpha i.val d.val
  arrive := a.beta i.val d.val
  low := 0
  ordered := Nat.zero_le _
  budget := by simpa using h.alpha _ i.isLt _ d.isLt

def invoice (h : a.Valid) (t T : ℕ) (w : Raw.Words) (limit : ℕ → ℕ) : Invoice a.D where
  miss := ⟨fun d => a.miss d.val,fun d => h.miss d.val d.isLt⟩
  rates := List.ofFn (a.rates h)
  fees := fun d => a.fees d.val
  F := a.F
  t := t
  R := a.R
  words := w
  tail := a.tail
  Z := T
  B := a.B
  ceiling := limit
  T := T

theorem count (h : a.Valid) (t T : ℕ) (w : Raw.Words) (limit : ℕ → ℕ) :
    (a.invoice h t T w limit).rates.length = a.m := by
  simp only [invoice,List.length_ofFn]

#print axioms count
end Packed.Markers.Bill.Fields
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
