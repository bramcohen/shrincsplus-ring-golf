import Uniform2754HighSourceOrderedEventOrdBillFields
import Uniform2754HighSourceOrderedEventOrdBillInvoice
import Uniform2754HighSourceOrderedEventOrdBillScale
import Uniform2754HighSourceOrderedEventOrdBillMarker

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Bill.Fields
open Marker

def data (a : Fields) : Data :=
  ⟨a.m,a.R,a.B,a.x,a.tail,a.words,a.weights⟩

variable (a : Fields) (I : Invoice a.D) (p : Phase)

structure Link (rs : Fin a.m → Days4 a.D) : Prop where
  rates : I.rates = List.ofFn rs
  phase : a.p = phaseCode p
  alpha : ∀ i : Fin a.m, ∀ d : Fin 4, a.alpha i.val d.val = (rs i d).resolve
  beta : ∀ i : Fin a.m, ∀ d : Fin 4, a.beta i.val d.val = (rs i d).arrive
  zero : ∀ i d, (rs i d).low = 0
  miss : ∀ d : Fin 4, a.miss d.val = I.miss.num d
  F : a.F = I.F
  fees : ∀ d : Fin 4, a.fees d.val = I.fees d
  R : a.R = I.R
  B : a.B = I.B
  tail : ∀ j ≤ 16, a.tail j = I.tail j
  words : ∀ c ≤ 16, ∀ i < 16, ∀ b, a.weights b c i ≠ 0 →
    a.words c i = I.words c (mask i)

theorem bit_eq (i : ℕ) (d : Fin 4) :
    testDay (phaseCode p) i d.val = filterDays (mask i) p d := by
  by_cases h : p = some d
  · simp [testDay,filterDays,h,phaseCode]
  have hn := (phaseCode_eq p d).not.mpr h
  simp [testDay,filterDays,h,Ne.symm hn,mask]

#print axioms bit_eq
end Packed.Markers.Bill.Fields
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
