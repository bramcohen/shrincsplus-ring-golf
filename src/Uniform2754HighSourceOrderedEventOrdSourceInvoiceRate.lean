import Uniform2754HighSourceOrderedEventOrdSourceHistoryCode
import Uniform2754HighSourceOrderedEventOrdSourceClock
import Uniform2754HighSourceOrderedEventOrdIntegerRates

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

def invoiceRate (c : Code.Clock) (a : Code.Site) (i : ℕ) (b : Bool) :=
  max (c.rate i a b)
    (if c.tick i + 9 ≤ c.j+1+a.age then (if b then 0 else 2^48)
     else if c.j+1+a.age ≤ c.tick i then historyRate a (c.g i) (c.free i) b
     else 0)

theorem sure_rate (c : Code.Clock) (a : Code.Site) (i : ℕ)
    (h : c.tick i + 9 ≤ c.j+1+a.age) (p : Units (2^48))
    (hp : invoiceRate c a i false ≤ p.resolve) :
    (p.rate (by decide)).resolve = 1 := by
  have hm : 2^48 ≤ p.resolve := by
    apply le_trans _ hp
    unfold invoiceRate
    apply le_trans _ (le_max_right ..)
    simp [h]
  have he : p.resolve = 2^48 := Nat.le_antisymm (le_trans (Nat.le_add_right _ _) p.budget) hm
  simp [Units.rate,he]

theorem live_rate (c : Code.Clock) (a : Code.Site) (i : ℕ) (b : Bool)
    (h : c.j+1+a.age ≤ c.tick i) :
    historyRate a (c.g i) (c.free i) b ≤ invoiceRate c a i b := by
  unfold invoiceRate
  apply le_trans _ (le_max_right ..)
  rw [if_neg (by omega : ¬c.tick i + 9 ≤ c.j+1+a.age),if_pos h]

#print axioms sure_rate
#print axioms live_rate
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
