import Uniform2754OutsideTripleAhead
import Uniform2754OutsideTripleOverlapActual
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window.Ahead
open Finset Contacts Batch Function Tensor Paths Repair
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 23000
variable {n : ℕ} {k : Fin 3} {j t : ℕ}

/-- Actual booked triple, terminal guard and an arbitrary nonnegative
continuation on the available history. In particular the next named tests
may occur nine slots after the repair. -/
theorem weighted (r : Ticket) (v : Names n) (early : 10 ≤ t)
    (gap : t-12+22 ≤ j+1) (hj : j ≤ 27) (hn : n ≤ 28)
    {U : Bucket n → ℚ} (nn : ∀ a,0 ≤ U a)
    (visible : ∀ a b, history k t (Prefix.named v) a = history k t (Prefix.named v) b → U a=U b) :
    mass (fun a => U a * booked k j r v a) (fun a => repair t k n a r) ≤
      (1923/1000000) * ∑ a,U a * booked k j r v a := by
  have card : (Prefix.named v).card = 3 := by
    rw [Prefix.named,card_image_of_injective _ v.2.injective,card_univ,Fintype.card_fin]
  have low : 2 ≤ (Prefix.named v).card := by omega
  have high : (Prefix.named v).card ≤ 8 := by omega
  have pos (a : Bucket n) : 0 ≤ U a * booked k j r v a := mul_nonneg (nn _) (indNN _)
  have none (i : Fin n) (hi : i ∉ Prefix.named v) (a : Bucket n) (x y : Ticket)
      (h : retained k t x = retained k t y) : U (update a i x) * booked k j r v (update a i x) ≤
      U (update a i y) * booked k j r v (update a i y) := by
    have u := visible (update a i x) (update a i y)
      (updateHistory _ i a (by simpa only [hi,decide_false] using ordinary h))
    rw [u,plain v i hi a h (by omega)]
  have some (i : Fin n) (hi : i ∈ Prefix.named v) (a : Bucket n) (x y : Ticket)
      (h : same k (t-12) x y) : U (update a i x) * booked k j r v (update a i x) ≤
      U (update a i y) * booked k j r v (update a i y) := by
    have u := visible (update a i x) (update a i y)
      (updateHistory _ i a (by simpa only [hi,decide_true] using delayed h))
    rw [u,held v i a h hj gap]
  have result := Units.window (r:=r) early (by omega) pos none some hn low high
  rw [card] at result
  exact result

theorem bookedBefore (r : Ticket) (v : Names n) (early : 10 ≤ t)
    (gap : t-12+22 ≤ j+1) (hj : j ≤ 27) (hn : n ≤ 28) :
    mass (booked k j r v) (fun a => repair t k n a r) ≤
      (1/512) * ∑ a,booked k j r v a := by
  have h := weighted (U:=fun _ => 1) (k:=k) r v early gap hj hn
    (fun _ => zero_le_one) (fun _ _ _ => rfl)
  simp only [one_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) (sum_nonneg fun _ _ => indNN _))

#print axioms bookedBefore
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window.Ahead
