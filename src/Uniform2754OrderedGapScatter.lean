import Uniform2754OrderedGapPackedRead
namespace Uniform2754.Small.Packed.Columns
open Finset Alias29.Radix
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 512

/-- One digit per outgoing position. The index can include survivor count,
port, and any additional readout prices. -/
def scatter (s m x : ℕ) (K : ℕ → ℕ) :=
  ∑ p ∈ range m, select s x p * K p

def payment (s m : ℕ) (f : ℕ → ℕ → ℕ) (K : ℕ → ℕ → ℕ) (j : ℕ) :=
  ∑ p ∈ range m, (∑ z ∈ range s, f p z) * K p j

theorem scatter_eq {s m : ℕ} {f : ℕ → ℕ → ℕ} (h : Bounded s m f)
    (N : ℕ) (K : ℕ → ℕ → ℕ) :
    scatter s m (word base s m f) (fun p => encode base N (K p)) =
      encode base N (payment s m f K) := by
  simp only [scatter,encode,payment,sum_mul]
  rw [sum_comm (s:=range N)]
  refine sum_congr rfl fun p hp => ?_
  rw [h.select_eq (mem_range.mp hp)]
  simp only [mul_sum,sum_mul,mul_assoc]

theorem payment_cap {s m : ℕ} {f : ℕ → ℕ → ℕ} (h : Bounded s m f)
    {K : ℕ → ℕ → ℕ} {j : ℕ} (hk : ∀ p < m, K p j ≤ 2^136) :
    payment s m f K j < base := by
  have cap (p) (hp : p < m) : (∑ z ∈ range s, f p z) ≤ 25*2^288 := by
    refine le_trans (sum_le_sum fun z hz => h.size p hp z (mem_range.mp hz)) ?_
    simpa only [sum_const,card_range,smul_eq_mul] using Nat.mul_le_mul_right (2^288) h.states
  unfold payment
  refine lt_of_le_of_lt (sum_le_sum fun p hp =>
    Nat.mul_le_mul (cap p (mem_range.mp hp)) (hk p (mem_range.mp hp))) ?_
  rw [sum_const,card_range,smul_eq_mul]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ h.cols) (by decide +kernel)

theorem scatter_limb {s m : ℕ} {f : ℕ → ℕ → ℕ} (h : Bounded s m f)
    {N : ℕ} {K : ℕ → ℕ → ℕ} (hk : ∀ p < m, ∀ j < N, K p j ≤ 2^136)
    {j : ℕ} (hj : j < N) :
    limb base (scatter s m (word base s m f) (fun p => encode base N (K p))) j =
      payment s m f K j := by
  rw [scatter_eq h,limb,←field]
  exact extract _ (by decide +kernel) N _ (fun x hx =>
    payment_cap h (fun p hp => hk p hp x hx)) j hj

#print axioms scatter_limb
end Uniform2754.Small.Packed.Columns
