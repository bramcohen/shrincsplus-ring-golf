import Uniform2754OrderedGapPiece
namespace Uniform2754.Small.Packed.Columns
open Finset Alias29.Radix
noncomputable section
set_option maxHeartbeats 800000


private theorem split_mod (x y b : ℕ) (hb : 0 < b)
    (h : y%b ≤ x%b) (le : y ≤ x) :
    (x-y)%b = x%b-y%b ∧ (x-y)/b = x/b-y/b := by
  have e := Nat.mod_add_div x b
  have f := Nat.mod_add_div y b
  have g := Nat.mul_le_mul_left b (show y/b ≤ x/b from Nat.div_le_div_right le)
  have t : x-y = (x%b-y%b)+ b*(x/b-y/b) := by
    rw [Nat.mul_sub]
    omega
  have r : x%b-y%b < b := lt_of_le_of_lt (Nat.sub_le ..) (Nat.mod_lt _ hb)
  rw [t,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt r,
    Nat.add_mul_div_left _ _ hb,Nat.div_eq_of_lt r,zero_add]
  exact ⟨rfl,rfl⟩

theorem mask_le (x mask j : ℕ) :
    limb base (x &&& mask) j ≤ limb base x j := by
  unfold limb base
  rw [←pow_mul,←Nat.shiftRight_eq_div_pow,←Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_and_distrib,Nat.and_mod_two_pow]
  exact Nat.and_le_left

theorem mask_split (x mask j : ℕ) :
    limb base x j = limb base (x &&& mask) j + limb base (x-(x &&& mask)) j := by
  have lo : (x &&& mask) % base^j ≤ x % base^j := by
    unfold base
    rw [←pow_mul,Nat.and_mod_two_pow]
    exact Nat.and_le_left
  have e := (split_mod x (x &&& mask) _ (by unfold base; positivity) lo Nat.and_le_left).2
  have f := (split_mod (x / base^j) ((x &&& mask) / base^j) base (by decide +kernel)
    (mask_le x mask j) (Nat.div_le_div_right Nat.and_le_left)).1
  unfold limb
  rw [e,f]
  exact (Nat.add_sub_of_le (mask_le x mask j)).symm

theorem Room.cap {N X j : ℕ} (h : Room N X) (hj : j < N) :
    limb base X j ≤ 625*2^240 := by
  obtain ⟨f,rfl,hf⟩ := h
  rw [limb,←field,extract _ (by decide +kernel : 0 < base) N f
    (fun i hi => lt_of_le_of_lt (hf i hi) (by decide +kernel)) j hj]
  exact hf j hj

def Sized (N x : ℕ) := ∀ j < N, limb base x j ≤ 1250*2^240

theorem Room.sized {N X Y : ℕ} (x : Room N X) (y : Room N Y) : Sized N (X+Y) := by
  intro j hj
  rw [x.join y hj]
  exact (Nat.add_le_add (x.cap hj) (y.cap hj)).trans (by decide +kernel)

theorem Sized.rest {N X : ℕ} (h : Sized N X) (mask : ℕ) : Sized N (X-(X &&& mask)) := by
  intro j hj
  exact le_trans (by rw [mask_split X mask j]; exact Nat.le_add_left ..) (h j hj)

theorem Sized.sum {N X j l : ℕ} (h : Sized N X)
    (hl : l ≤ 50) (hj : j+l ≤ N) :
    piece X j l = ∑ i ∈ range l, limb base X (j+i) := by
  rw [piece_mod]
  apply Nat.mod_eq_of_lt
  refine lt_of_le_of_lt (sum_le_sum fun i hi => h (j+i)
    (by have := mem_range.mp hi;omega)) ?_
  rw [sum_const,card_range,smul_eq_mul]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hl) (by decide +kernel)

#print axioms mask_split
#print axioms Sized.sum
end
end Uniform2754.Small.Packed.Columns
