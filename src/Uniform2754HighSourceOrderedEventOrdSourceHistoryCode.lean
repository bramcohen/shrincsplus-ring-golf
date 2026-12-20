import Uniform2754HighSourceOrderedEventOrdSourcePaymentCode

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

/-- Resolution and arrival use the same 48-bit scale as Site.rate. -/
def historyRate (a : Code.Site) (g : ℕ) (free b : Bool) :=
  max (a.rate g free b)
    (if g = a.age+11 ∧ free then 2^(39-b.toNat)
     else if a.prior g then 2*a.units g b else 0)

theorem history_pad (a : Code.Site) (g : ℕ)
    (h : a.age+10 < g ∨ a.prior g = true) (b : Bool) :
    2^(38-b.toNat) ≤ historyRate a g true b := by
  unfold historyRate
  apply le_trans _ (le_max_left ..)
  simp only [Code.Site.rate,ite_true]
  split
  · exact le_rfl
  next hn =>
    rw [if_pos (h.resolve_left hn)]
    exact le_max_left ..

theorem history_first (a : Code.Site) (g : ℕ) (hu : g ≤ a.age+10) (free b : Bool) :
    a.units g b ≤ historyRate a g free b := by
  unfold historyRate
  apply le_trans _ (le_max_left ..)
  unfold Code.Site.rate
  rw [if_neg (not_lt.mpr hu)]
  split
  · exact le_max_right ..
  exact le_rfl

theorem history_again (a : Code.Site) (g : ℕ) (hu : g ≤ a.age+10) (free b : Bool)
    (hp : a.prior g = true) : 2*a.units g b ≤ historyRate a g free b := by
  unfold historyRate
  apply le_trans _ (le_max_right ..)
  rw [if_neg (by omega : ¬(g = a.age+11 ∧ free = true)),if_pos hp]

theorem history_eleven (a : Code.Site) (b : Bool) :
    2^(39-b.toNat) ≤ historyRate a (a.age+11) true b := by
  unfold historyRate
  apply le_trans _ (le_max_right ..)
  simp

#print axioms history_again
#print axioms history_pad
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
