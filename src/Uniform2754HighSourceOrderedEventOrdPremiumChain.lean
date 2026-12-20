import Uniform2754HighSourceOrderedEventOrdPremiumScale
import Uniform2754HighSourceOrderedMarkov

/-! Propagate per-block comparisons through the true expectation. The
physical block number may run backwards in the recursion. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {X : Type} [Fintype X] (u j : ℕ) (R : ℕ → Finset (Fin 4))
    (index : ℕ → ℕ) (T : ℕ → X → X → ℚ)
    (g : X → ℚ) (V : ℕ → X → ℚ)

theorem scaled_et (n : ℕ) (ht : ∀ i < n, ∀ x y, 0 ≤ T i x y)
    (h0 : ∀ x, g x ≤ V 0 x)
    (hs : ∀ i < n, ∀ x, ∑ y, T i x y * V i y ≤
      blockScale u j (index i) (R (index i)) * V (i+1) x) :
    ∀ x, ET T g n x ≤ (∏ i ∈ range n, blockScale u j (index i) (R (index i))) * V n x := by
  induction n with
  | zero => simpa [ET] using h0
  | succ n ih =>
    intro x
    have prev := ih (fun i hi => ht i (by omega)) (fun i hi => hs i (by omega))
    let c := ∏ i ∈ range n, blockScale u j (index i) (R (index i))
    have hc : 0 ≤ c := prod_nonneg fun i _ => zero_le_one.trans (scale_pos u j _ _)
    rw [ET,prod_range_succ,mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hs n (by omega) x) hc)
    rw [mul_sum]
    apply sum_le_sum
    intro y _
    rw [mul_left_comm c]
    exact mul_le_mul_of_nonneg_left (prev y) (ht n (by omega) x y)

theorem cell_et (n : ℕ) (hinj : Set.InjOn index ↑(range n))
    (ht : ∀ i < n, ∀ x y, 0 ≤ T i x y)
    (h0 : ∀ x, g x ≤ V 0 x)
    (hs : ∀ i < n, ∀ x, ∑ y, T i x y * V i y ≤
      blockScale u j (index i) (R (index i)) * V (i+1) x)
    (hn : ∀ x, 0 ≤ V n x) (x : X) :
    ET T g n x ≤ (if cutoffCell u j then
      (if suffixDays (R (firstQ j)) then (2:ℚ) else 4) else 1) * V n x := by
  have h := scale_all u j ((range n).image index) R
  rw [prod_image hinj] at h
  exact (scaled_et u j R index T g V n ht h0 hs x).trans
    (mul_le_mul_of_nonneg_right h (hn x))

#print axioms cell_et
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
