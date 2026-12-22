import Uniform2754OrderedGapDominance
import Uniform2754OrderedGapDirected
namespace Uniform2754.Small.Packed.Columns
open Finset Alias29.Radix
noncomputable section
set_option maxHeartbeats 800000


theorem covers_pool {α : Type} (S : Finset α) (N : ℕ) (X j : α → ℕ) (t : ℕ → ℕ)
    (hs : S.card ≤ 2^18)
    (fit : ∀ a ∈ S, ∀ d < N, limb base (X a) (j a+d) < 2^232)
    (small : ∀ d < N, t d ≤ 2^104)
    (check : covers N (encode base N (fun d => t d * 2^129))
      (∑ a ∈ S, strip (X a) (j a) N))
    (i : ℕ) (hi : i < N) :
    (∑ a ∈ S, limb base (X a) (j a+i)) ≤ t i * 2^129 := by
  let f := fun d => ∑ a ∈ S, limb base (X a) (j a+d)
  have eq : (∑ a ∈ S, strip (X a) (j a) N) = encode base N f := by
    simp only [strip_eq,encode,f,sum_mul]
    exact sum_comm
  rw [eq] at check
  refine covers_le _ f ?_ ?_ check i hi
  · exact fun d hd => lt_of_le_of_lt (Nat.mul_le_mul_right _ (small d hd)) (by decide +kernel)
  intro d hd
  refine le_trans (sum_le_sum fun a ha => (fit a ha d hd).le) ?_
  rw [sum_const,smul_eq_mul]
  exact le_trans (Nat.mul_le_mul_right _ hs) (by decide +kernel)

theorem pool_state {α : Type} (S : Finset α) (N : ℕ) (X j : α → ℕ) (t : ℕ → ℕ)
    (hs : S.card ≤ 2^18)
    (fit : ∀ a ∈ S, ∀ d < N, limb base (X a) (j a+d) < 2^232)
    (small : ∀ d < N, t d ≤ 2^104)
    (check : covers N (encode base N (fun d => t d * 2^129))
      (∑ a ∈ S, strip (X a) (j a) N))
    (i : ℕ) (hi : i < N) :
    (∑ a ∈ S, Directed.bill (limb base (X a) (j a+i))) ≤ Directed.state (t i) := by
  have h := Directed.state_bound (covers_pool S N X j t hs fit small check i hi)
  simpa only [Directed.bill,Nat.cast_sum,sum_div] using h

#print axioms pool_state
end
end Uniform2754.Small.Packed.Columns
