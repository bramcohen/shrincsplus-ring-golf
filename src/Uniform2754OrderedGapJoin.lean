import Uniform2754OrderedGapScatter
namespace Uniform2754.Small.Packed.Columns
open Finset Alias29.Radix
noncomputable section
set_option maxHeartbeats 700000

def Room (N X : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, X = encode base N f ∧ ∀ j < N, f j ≤ 625*2^240

theorem scatter_room {s m : ℕ} {f : ℕ → ℕ → ℕ} (h : Bounded s m f)
    {N : ℕ} {K : ℕ → ℕ → ℕ} (hk : ∀ p < m, ∀ j < N, K p j ≤ 2^64) :
    Room N (scatter s m (word base s m f) (fun p => encode base N (K p))) := by
  refine ⟨payment s m f K,scatter_eq h N K,?_⟩
  intro j hj
  have cap (p) (hp : p < m) : (∑ z ∈ range s, f p z) ≤ 25*2^176 := by
    refine le_trans (sum_le_sum fun z hz => h.size p hp z (mem_range.mp hz)) ?_
    simpa only [sum_const,card_range,smul_eq_mul] using Nat.mul_le_mul_right (2^176) h.states
  unfold payment
  refine le_trans (sum_le_sum fun p hp =>
    Nat.mul_le_mul (cap p (mem_range.mp hp)) (hk p (mem_range.mp hp) j hj)) ?_
  rw [sum_const,card_range,smul_eq_mul]
  exact (Nat.mul_le_mul_right _ h.cols).trans (by decide +kernel)

theorem Room.join {N X Y j : ℕ} (x : Room N X) (y : Room N Y) (hj : j < N) :
    limb base (X+Y) j = limb base X j + limb base Y j := by
  obtain ⟨f,rfl,hf⟩ := x
  obtain ⟨g,rfl,hg⟩ := y
  have small : 625*2^240 + 625*2^240 < base := by decide +kernel
  have both (i) (hi : i < N) : f i + g i < base :=
    lt_of_le_of_lt (Nat.add_le_add (hf i hi) (hg i hi)) small
  have read (a : ℕ → ℕ) (ha : ∀ i < N, a i < base) :
      limb base (encode base N a) j = a j := by
    rw [limb,←field]
    exact extract _ (by decide +kernel) N a ha j hj
  have e : encode base N f + encode base N g = encode base N (fun i => f i + g i) := by
    simp only [encode,add_mul,sum_add_distrib]
  rw [e,read _ both,read f (fun i hi => by have := both i hi;omega),
    read g (fun i hi => by have := both i hi;omega)]

#print axioms Room.join
#print axioms scatter_room
end
end Uniform2754.Small.Packed.Columns
