import Uniform2754HighSourceOrderedEventOrdWindowModel

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Replay
variable (T : Replay) (k : Fin 3) (q m : ℕ)

theorem backward (h : T.Checks k q m) (hp : T.Pads k q m)
    (G : ℕ → Population q → ℚ) (hm : T.Markers k q m G)
    (hs : T.Suffix k q G) (hg : exitChecks k q T.V 11 (G 11))
    (d : ℕ) (hl : T.first ≤ d) (hr : d ≤ 11) :
    exitChecks k q T.V d (G d) := by
  induction hr using Nat.decreasingInduction with
  | self => exact hg
  | of_succ d hd ih =>
    let b : Fin 11 := ⟨d,hd⟩
    have he : exitChecks k q T.V (b.val+1) (G (b.val+1)) := ih (by omega)
    by_cases ht : b.val < T.stop
    · exact T.middle k q m h hp G hm b hl ht he
    have hs' : T.stop ≤ b.val := le_of_not_gt ht
    have eq : G d = fun w => charge k b w (T.rule b) * G (d+1) w := funext (hs b hs')
    rw [eq]
    exact exit_plain k b _ _ _ (h.suffixRows b hs' hd) he

def amount (k : Fin 3) (q : ℕ) := initialPrice k q (T.V 0)

theorem price (h : T.Checks k q m) (hp : T.Pads k q m)
    (G : ℕ → Population q → ℚ) (hm : T.Markers k q m G)
    (hs : T.Suffix k q G) (hg : exitChecks k q T.V 11 (G 11)) :
    avg (fun z => accumulated k T.rule 0 T.first z * G T.first z) ≤ T.amount k q := by
  have hd := h.order.trans h.end_le
  have he := T.backward k q m h hp G hm hs hg T.first le_rfl hd
  rw [amount,price_tail]
  exact from_zero_conditional k q T.rule T.V T.first hd h.prefixRows (G T.first) he

#print axioms price
end Replay
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
