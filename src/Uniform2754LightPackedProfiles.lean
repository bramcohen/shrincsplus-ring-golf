import Uniform2754LightPackedDot
import Uniform2754LightSwar
/-!
UNTESTED (not built by the author).

Comparing selected digits of a packed product with a packed bound.  In the packed layout of the step ratio, only the
digits `L-1+L*m` of the product `encode R L a * encode R (L*M) w` carry meaning (the dot product of the arrival vector
`a` with the reversed profile `m`); the other digits are cross terms.  The check compares all digits by one subtraction
(`LightSwar`) but reads only the selected positions, so a bound vector `b` may hold arbitrary small values elsewhere.

* `conv_profile`: the convolution entry at `L-1+L*m` is the dot product of `a` with profile `m`;
* `packedLeAt`: the `Bool` testing the guard digit of `Y + guard - X` at a list of positions;
* `profile_le_of_check`: if `packedLeAt` passes at the positions `L-1+L*m`, `m < M`, with `X` the packed product and `Y`
  the packing of `b` (all convolution entries and entries of `b` below `H`, base `R ≥ 2H`) then each dot product is at
  most `b (L-1+L*m)`.

No `sorry`.
-/
namespace Uniform2754.LightPackedProfiles
open Finset Alias29.Radix Uniform2754.LightKronecker Uniform2754.LightPackedDot Uniform2754.LightSwar

theorem conv_profile (L M : Nat) (hL : 0 < L) (a w : Nat → Nat) (ha : ∀ i, L ≤ i → a i = 0)
    (m : Nat) (hm : m < M) :
    conv a w (L - 1 + L * m) = ∑ j ∈ range L, a j * w (L * m + (L - 1 - j)) := by
  rw [conv_dot a w L (L - 1 + L * m) ha (by omega)]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  have : L - 1 + L * m - j = L * m + (L - 1 - j) := by omega
  rw [this]

/-- The guard digit of `Y + guard - X` is at least `H` at every listed position. -/
def packedLeAt (R H l : Nat) (pos : List Nat) (X Y : Nat) : Bool :=
  pos.all fun i => decide (H ≤ unpack R (Y + encode R l (fun _ => H) - X) i)

theorem profile_le_of_check (R H L M : Nat) (hR : 0 < R) (hH : 2 * H ≤ R) (hL : 0 < L)
    (a w b : Nat → Nat) (ha : ∀ i, L ≤ i → a i = 0) (hw : ∀ i, L * M ≤ i → w i = 0)
    (hconv : ∀ n, n < L + L * M + 1 → conv a w n < H) (hb : ∀ n, n < L + L * M + 1 → b n < H)
    (h : packedLeAt R H (L + L * M + 1) ((List.range M).map fun m => L - 1 + L * m)
      (encode R L a * encode R (L * M) w) (encode R (L + L * M + 1) b) = true) :
    ∀ m, m < M → ∑ j ∈ range L, a j * w (L * m + (L - 1 - j)) ≤ b (L - 1 + L * m) := by
  intro m hm
  have hmM : L * m ≤ L * M := Nat.mul_le_mul_left L (Nat.le_of_lt hm)
  have hi : L - 1 + L * m < L + L * M + 1 := by omega
  rw [encode_mul R L (L * M) a w ha hw] at h
  unfold packedLeAt at h
  rw [List.all_eq_true] at h
  have h1 := h (L - 1 + L * m) (List.mem_map.mpr ⟨m, List.mem_range.mpr hm, rfl⟩)
  have h2 := (swar_le R H (L + L * M + 1) hR hH (conv a w) b hconv hb (L - 1 + L * m) hi).mp
    (of_decide_eq_true h1)
  rw [conv_profile L M hL a w ha m hm] at h2
  exact h2

#print axioms conv_profile
#print axioms profile_le_of_check
end Uniform2754.LightPackedProfiles
