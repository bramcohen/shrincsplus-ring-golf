import Uniform2754LightSwar
/-!
UNTESTED (not built by the author).

The kernel-evaluable check of a family of comparisons between packed digit vectors.  `packedLe R H l X Y` is the
`Bool` that tests the guard digit of `Y + guard - X` at the first `l` digits; `packedLe_sound` says that if it is
`true` for the packings of `a` and `b` then `a i ≤ b i` for every `i < l` (`LightSwar`).  No `sorry`.
-/
namespace Uniform2754.LightPackedCheck
open Finset Alias29.Radix Uniform2754.LightSwar

/-- The packed comparison: every guard digit of `Y + guard - X` is at least `H`. -/
def packedLe (R H l X Y : Nat) : Bool :=
  (List.range l).all fun i => decide (H ≤ unpack R (Y + encode R l (fun _ => H) - X) i)

theorem packedLe_sound (R H l : Nat) (hR : 0 < R) (hH : 2 * H ≤ R) (a b : Nat → Nat)
    (ha : ∀ i, i < l → a i < H) (hb : ∀ i, i < l → b i < H)
    (h : packedLe R H l (encode R l a) (encode R l b) = true) : ∀ i, i < l → a i ≤ b i := by
  intro i hi
  unfold packedLe at h
  rw [List.all_eq_true] at h
  have h1 := h i (List.mem_range.mpr hi)
  exact (swar_le R H l hR hH a b ha hb i hi).mp (of_decide_eq_true h1)

#print axioms packedLe_sound
end Uniform2754.LightPackedCheck
