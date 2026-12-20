import Uniform2754HighSourceOrderedEventOrdBillWeight
import Uniform2754HighSourceOrderedEventOrdBillBatch

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Bill

structure Data where
  count : ℕ
  radix : ℕ
  base : ℕ
  marker : ℕ → ℕ → ℕ
  tail : ℕ → ℕ
  words : ℕ → ℕ → ℕ
  scale : Bool → ℕ → ℕ → ℕ

namespace Data
variable (a : Data) {D : ℕ} (I : Invoice D) (p : Phase) (q m : ℕ)

def build :=
  pricePage a.count a.radix a.base a.marker a.tail a.words a.scale

structure Ready : Prop where
  count : a.count = I.rates.length
  radix : a.radix = I.R
  base : a.base = I.B
  marker : ∀ i < 16, ∀ r, r = 1 ∨ r = I.B → a.marker r i = X I p r i
  tail : ∀ j ≤ 16, a.tail j = I.tail j
  scale : ∀ c ≤ 16, ∀ i < 16, ∀ b, a.scale b c i = weight I p q m b c i
  words : ∀ c ≤ 16, ∀ i < 16, ∀ b, a.scale b c i ≠ 0 →
    a.words c i = I.words c (mask i)

theorem left_eq (h : a.Ready I p q m) {i : ℕ} (hi : i < 16)
    {r : ℕ} (hr : r = 1 ∨ r = I.B) :
    a.build.left r i = left I p r i := by
  simp only [build,pricePage,h.count,h.marker i hi r hr,extend_eq,left,X]
  congr 1
  apply sum_congr rfl
  intro j _
  simp only [reverseTail,h.tail _ (min_le_left _ _)]

theorem right_eq (h : a.Ready I p q m) {c i : ℕ} (hc : c ≤ 16) (hi : i < 16)
    (b : Bool) (r : ℕ) :
    a.build.right b r c i = right I p q m b r c i := by
  rw [←Bill.right_eq,←h.scale c hc i hi b]
  simp only [build,pricePage,h.radix]
  by_cases hz : a.scale b c i = 0
  · simp [hz,column]
  rw [h.words c hc i hi b hz]

#print axioms left_eq
#print axioms right_eq
end Data
end Packed.Markers.Bill
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
