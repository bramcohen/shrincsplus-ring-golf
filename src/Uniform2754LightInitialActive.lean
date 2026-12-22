import Uniform2754LightInitViewFull
import Uniform2754LightFitStripSum

/-! UNTESTED. The active initial view bounded through pass ceilings: the head `viewFirst`, the later terms `viewLater` and the head-and-tail form, with
the zero wild shortcut (no tail term is charged) and `y` restricted to the actual sum. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightCost Uniform2754.LightPriceDigits Uniform2754.LightCountBill
open WarmCore.Intake.Light

/-- UNTESTED. The head is bounded by the double sum of per-`a, c` pass ceilings. -/
theorem viewFirst_le (q : Nat) (i : Fin 3) (k : Nat) (d : StripInputs) (x y : Nat) (ceil : Nat → Nat → Nat)
    (h : ∀ a, a < (if x == 0 then 1 else 2) → ∀ c, c < (if y == 0 then 1 else 2) →
      splitPass (fixedRate i 1) (fixedRadix16 1) q k x y a c (d.menu 1)
        (initialDigit q k x (fun a' => d.ordinary 1 x 0 0 a' 0 0) (d.wild 1) (d.counts 1 x) y a c) (d.lanes 1) ≤ ceil a c) :
    viewFirst q i k d x y ≤
      sumTo (fun a => sumTo (ceil a) (if y == 0 then 1 else 2)) (if x == 0 then 1 else 2) := by
  unfold viewFirst
  apply sumTo_le_sumTo; intro a ha
  apply sumTo_le_sumTo; intro c hc
  exact h a ha c hc

/-- UNTESTED. The later terms are bounded the same way through the bare digits. -/
theorem viewLater_le (q : Nat) (i : Fin 3) (k : Nat) (d : StripInputs) (x y : Nat) (ceil : Nat → Nat → Nat)
    (h : ∀ a, a < (if x == 0 then 1 else 2) → ∀ c, c < (if y == 0 then 1 else 2) →
      splitPass (fixedRate i 1) (fixedRadix16 1) q k x y a c (d.menu 1)
        (bareDigit q k x (d.counts 1 x) y c) (d.lanes 1) ≤ ceil a c) :
    viewLater q i k d x y ≤
      sumTo (fun a => sumTo (ceil a) (if y == 0 then 1 else 2)) (if x == 0 then 1 else 2) := by
  unfold viewLater
  apply sumTo_le_sumTo; intro a ha
  apply sumTo_le_sumTo; intro c hc
  exact h a ha c hc

/-- UNTESTED. The head-and-tail form is bounded by the head ceiling plus the wild count times the tail ceiling; with a zero wild count the tail is not
charged and its data are not read. -/
theorem viewHeadTail_le (r : Nat) (f g : Nat → Nat) (n F G : Nat)
    (hf : n ≠ 0 → f 0 ≤ F) (hg : r ≠ 0 → sumTo (fun j => g (j+1)) (n-1) ≤ G) :
    viewHeadTail r f g n ≤ F + (if r = 0 then 0 else r * G) := by
  unfold viewHeadTail
  by_cases hn : n = 0
  · rw [if_pos hn]; exact Nat.zero_le _
  · rw [if_neg hn]
    by_cases hr : r = 0
    · rw [if_pos hr, if_pos hr]
      exact Nat.add_le_add_right (hf hn) 0
    · rw [if_neg hr, if_neg hr]
      exact Nat.add_le_add (hf hn) (Nat.mul_le_mul_left _ (hg hr))

#print axioms viewFirst_le
#print axioms viewLater_le
#print axioms viewHeadTail_le
end Uniform2754.LightNumericBill
