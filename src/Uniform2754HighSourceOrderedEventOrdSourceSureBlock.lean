import Uniform2754HighSourceOrderedEventOrdSourceSureJournal
import Uniform2754HighSourceOrderedEventOrdSourceBeforePin
import Uniform2754HighSourceOrderedEventOrdSourceDropDates

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
open Marker

theorem sure_block (u : Fin 3) (r : Ticket) (j age z : ℕ) (ha : age ≤ 6)
    (hz : z ≤ 64) (a : ℕ) (hs : a+4 ≤ j+1+age) (ht : j+1+age ≤ a+10)
    {f : Value} (hf : Marker.Good f) (n : ℕ) (x : Res)
    (R : Schedule) (hzero : ∀ d, (R d).low = 0)
    (hpay : ∀ d : Fin 4, a+d.val+9 ≤ j+1+age → (R d).resolve = 1)
    (s : Ticket) (hp : occupied u r j (age,z) s) :
    journal u r s f n a x [0,1,2,3] ≤ roll R f [0,1,2,3] .active x n := by
  apply sure_journal u r s a R hzero hf n a _ (block_days a) _ _ x
  · exact before_off u r j age z ha hz s hp hs (by simp; omega)
  intro d _ hc
  apply hpay
  by_contra! hn
  rcases hc with ho|hr
  · exact before_off u r j age z ha hz s hp (by omega) (by omega) ho
  exact before_miss u r j age z ha hz s hp (by omega) (by omega) hr

#print axioms sure_block
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
