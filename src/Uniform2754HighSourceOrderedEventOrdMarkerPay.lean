import Uniform2754HighSourceOrderedEventOrdMarkerRoll
import Uniform2754HighSourceOrderedEventOrdWindowMonotone

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Marker

def safe (p : Phase) (x : Res) : Res := fun i => if p = some i then false else x i

variable (p : Phase) (fee : Fin 4 → ℚ) (hf : ∀ i, 0 ≤ fee i ∧ fee i ≤ 1)
  {x y : Res} {v w : ℕ → ℚ}
include hf

theorem bit_nn (i : Fin 4) (t : Bool) : 0 ≤ bitPrice p fee i t := by
  unfold bitPrice
  split_ifs <;> first | exact (hf i).1 | norm_num

theorem bit_le (h : x ≤ y) (l : List Outcome) (i : Fin 4) :
    bitPrice p fee i (collected (safe p x) l i) ≤
    bitPrice p fee i (collected (safe p y) l i) := by
  by_cases he : p = some i
  · simp [collected,safe,he]
  have hi := h i
  cases hx : x i <;> cases hy : y i <;>
    simp [collected,safe,he,bitPrice,hx,hy] at hi ⊢
  split <;> first | exact (hf i).2 | exact le_rfl
  exact False.elim ((by decide : ¬ true ≤ false) hi)

theorem pay_le_pay (h : x ≤ y) (hn : ∀ i ≤ 16, 0 ≤ v i)
    (hv : ∀ i ≤ 16, v i ≤ w i) (n : ℕ) (l : List Outcome) :
    fullPay p (safe p x) fee v n l ≤ fullPay p (safe p y) fee w n l := by
  unfold fullPay
  exact mul_le_mul (prod_le_prod (fun i _ => bit_nn p fee hf i _)
    (fun i _ => bit_le p fee hf h l i)) (hv _ (min_le_left _ _))
    (hn _ (min_le_left _ _)) (prod_nonneg fun i _ => bit_nn p fee hf i _)

#print axioms pay_le_pay
end Marker
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
