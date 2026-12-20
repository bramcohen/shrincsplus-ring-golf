import Uniform2754HighSourceOrderedEventOrdSortPerm
import Uniform2754HighSourceOrderedEventOrdSortLaw

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

theorem sort_status (l : List Bool) :
    l.Perm (List.replicate (l.count true) true ++ List.replicate (l.count false) false) := by
  rw [List.perm_iff_count]
  intro c
  cases c <;> simp [List.count_replicate]

variable (k : Fin 3) (x : Ticket) (b : Fin 11) (p : Phase) (xs : List Helper)
  (paid : Res) (fee : Fin 4 → ℚ) (tail : ℕ → ℚ) (g : ℕ)

def statusCount (xs : List Helper) (c : Bool) := (xs.map Helper.companion).count c

theorem group_table :
    meanTable k (4*b.val) p paid fee tail g (xs.map (uniformRow x b)) =
      meanTable k (4*b.val) p paid fee tail g
        (List.replicate (statusCount xs true) (commonRow x b true) ++
          List.replicate (statusCount xs false) (commonRow x b false)) := by
  let l := xs.map Helper.companion
  apply Eq.trans (b := meanTable k (4*b.val) p paid fee tail g (l.map (commonRow x b)))
  · simp only [meanTable,common_counts,l,List.length_map]
  apply table_perm
  simpa only [List.map_append,List.map_replicate,statusCount,l] using
    (sort_status l).map (commonRow x b)

theorem group_book :
    meanTable k (4*b.val) p paid fee tail g (xs.map (uniformRow x b)) =
      bookPay k (4*b.val) p (statusCount xs true) (statusCount xs false) paid fee tail g
        (frequency (wordDigits b (readWord b x)) (wordDigits b)) := by
  have hc := common_book x b true
  have hb := common_book x b false
  rw [group_table,win_table k (4*b.val) p _ _ _ _ hc.start hb.start,
    uniform_frequency _ _ _ hc.mass hc.compare,
    uniform_frequency _ _ _ hb.mass hb.compare]
  rfl

#print axioms group_book
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
