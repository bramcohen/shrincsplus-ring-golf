import Uniform2754HighSourceOrderedEventOrdBellmanBackward
import Uniform2754HighSourceOrderedEventOrdBellmanBlock

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (x : Ticket) (a : ℕ) (pat : Pat) (endPay : Res → Bool → ℚ)
  (H K : Ticket → Prop)

/-- One helper over four days. K may be any union of complete histories
at the start of the block under a rank restriction H fixing the four wins.
The terminal payoff can be signed. -/
theorem compare_block (checks : Checks k a pat endPay)
    (hr : ranksOnly H) (hw : matchesPat x a H pat) (hk : logEvent k x H K a)
    (ht : a+4 ≤ 46) (c : Bool) (hc : ∀ y, K y → decide (onS k x y a) = c) :
    weight K (fun y => endPay (board k x a 4 y) (decide (onS k x y (a+4)))) ≤
      probability K * backward k a pat endPay 4 (fun _ => false) c := by
  exact fixed_block k x a (prices k a pat endPay) H K pat
    (prices_rows k a pat endPay checks) hr hw hk ht c hc

theorem compare_log (checks : Checks k a pat endPay)
    (hr : ranksOnly H) (hw : matchesPat x a H pat) (ht : a+4 ≤ 46) (z : Ticket) :
    let L := sameLog k x H z a
    weight L (fun y => endPay (board k x a 4 y) (decide (onS k x y (a+4)))) ≤
      probability L * backward k a pat endPay 4 (fun _ => false) (decide (onS k x z a)) := by
  have hk : logEvent k x H (sameLog k x H z a) a := by
    refine ⟨fun _ h => h.1,?_⟩
    intro u hu y h
    exact ⟨h.1,fun d hd => (h.2.1 d hd).trans (hu.2.1 d hd),
      fun d hd => (h.2.2 d hd).trans (hu.2.2 d hd)⟩
  apply compare_block k x a pat endPay H _ checks hr hw hk ht
  intro y h
  simp only [h.2.2 a le_rfl]

#print axioms compare_block
#print axioms compare_log
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
