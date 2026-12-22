import Uniform2754OrderedGapRouteWords
namespace Uniform2754.Small.Packed.Columns
open Finset Alias29.Radix
noncomputable section
set_option maxHeartbeats 800000


def covers (N target source : ℕ) :=
  let flags := repeatLane N (2^255)
  ((flags + target - source) &&& flags) = flags

theorem flag_le {N X i : ℕ} (hi : i < N)
    (check : (X &&& repeatLane N (2^255)) = repeatLane N (2^255)) :
    2^255 ≤ limb base X i := by
  have h := mask_le X (repeatLane N (2^255)) i
  rw [check,repeat_encode] at h
  have e : limb base (encode base N (fun _ => 2^255)) i = 2^255 := by
    rw [limb,←field]
    exact extract _ (by decide +kernel) N _ (fun _ _ => by decide +kernel) i hi
  rwa [e] at h

theorem covers_le {N : ℕ} (t v : ℕ → ℕ)
    (ht : ∀ i < N, t i < 2^255) (hv : ∀ i < N, v i ≤ 2^255)
    (check : covers N (encode base N t) (encode base N v))
    (i : ℕ) (hi : i < N) : v i ≤ t i := by
  let f := fun j => 2^255 + t j - v j
  have eq : repeatLane N (2^255) + encode base N t - encode base N v = encode base N f := by
    apply Nat.sub_eq_of_eq_add
    rw [repeat_encode]
    simp only [encode,←sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [←add_mul,←add_mul,show f j + v j = 2^255 + t j from
      Nat.sub_add_cancel ((hv j (mem_range.mp hj)).trans (Nat.le_add_right ..))]
  have bound (j) (hj : j < N) : f j < base := by
    unfold f base
    have := ht j hj
    omega
  unfold covers at check
  dsimp only at check
  rw [eq] at check
  have e := flag_le hi check
  rw [limb,←field,extract _ (by decide +kernel) N f bound i hi] at e
  unfold f at e
  omega

theorem covers_words {N X Y : ℕ}
    (ht : ∀ i < N, limb base X i < 2^255) (hv : ∀ i < N, limb base Y i ≤ 2^255)
    (check : covers N (strip X 0 N) (strip Y 0 N))
    (i : ℕ) (hi : i < N) : limb base Y i ≤ limb base X i := by
  simp only [strip_eq,zero_add] at check
  exact covers_le _ _ ht hv check i hi

#print axioms covers_words
end
end Uniform2754.Small.Packed.Columns
