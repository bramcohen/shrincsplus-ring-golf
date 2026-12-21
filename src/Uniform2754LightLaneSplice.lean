import Uniform2754LightLaneOps
/-!
UNTESTED (not built by the author).

The splice of the pilot's `start` step: with `main = encode R (l+d+u) a` and `reset = encode R (l+d+u') r`,

`(main - (main &&& mask (w*(l+d)))) + ((reset &&& mask (w*(l+d))) - (reset &&& mask (w*l)))`

is the packing of the lanes that are `0` below `l`, `r i` on `[l, l+d)` and `a i` from `l+d` on
(all lanes below `2^w`, `R = 2^w`).  Uses `crop_and` and `encode_split` of `LightLaneOps`.  No `sorry`.
-/
namespace Uniform2754.LightLaneSplice
open Finset Alias29.Radix Uniform2754.LightMaskedCheck Uniform2754.LightLaneOps

theorem encode_congr (R n : Nat) (f g : Nat → Nat) (h : ∀ i, i < n → f i = g i) :
    encode R n f = encode R n g := by
  unfold encode
  exact Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]

theorem encode_mul_const (R n c : Nat) (a : Nat → Nat) :
    encode R n a * c = encode R n (fun i => a i * c) := by
  rw [Nat.mul_comm]
  have := enc_scale R n c a
  rw [← this]
  exact encode_congr R n _ _ fun i _ => Nat.mul_comm _ _

theorem encode_zero_lanes (R n : Nat) : encode R n (fun _ => 0) = 0 := by
  simp [encode]

theorem splice (w l d u u' : Nat) (a r : Nat → Nat)
    (ha : ∀ j, j < l + d → a j < 2 ^ w) (hr : ∀ j, j < l + d → r j < 2 ^ w) :
    (encode (2 ^ w) (l + d + u) a - (encode (2 ^ w) (l + d + u) a &&& mask (w * (l + d)))) +
      ((encode (2 ^ w) (l + d + u') r &&& mask (w * (l + d))) -
        (encode (2 ^ w) (l + d + u') r &&& mask (w * l))) =
    encode (2 ^ w) (l + d + u) (fun i => if i < l then 0 else if i < l + d then r i else a i) := by
  have hr1 : ∀ j, j < l → r j < 2 ^ w := fun j hj => hr j (by omega)
  rw [crop_and w (l + d) u a ha, crop_and w (l + d) u' r hr]
  have hrl : encode (2 ^ w) (l + d + u') r &&& mask (w * l) = encode (2 ^ w) l r := by
    have := crop_and w l (d + u') r hr1
    rwa [show l + (d + u') = l + d + u' by ring] at this
  rw [hrl]
  have s1 := encode_split (2 ^ w) (l + d) u a
  have s2 := encode_split (2 ^ w) l d r
  have s3 := encode_split (2 ^ w) (l + d) u (fun i => if i < l then 0 else if i < l + d then r i else a i)
  have s4 := encode_split (2 ^ w) l d (fun i => if i < l then 0 else if i < l + d then r i else a i)
  have c1 : encode (2 ^ w) l (fun i => if i < l then 0 else if i < l + d then r i else a i) = 0 := by
    exact (encode_congr (2 ^ w) l _ (fun _ => 0) fun i hi => by simp [hi]).trans (encode_zero_lanes _ _)
  have c2 : encode (2 ^ w) d (fun j => (fun i => if i < l then 0 else if i < l + d then r i else a i) (l + j)) =
      encode (2 ^ w) d (fun j => r (l + j)) := by
    refine encode_congr _ _ _ _ fun j hj => ?_
    have h1 : ¬ l + j < l := by omega
    have h2 : l + j < l + d := by omega
    simp [h1, h2]
  have c3 : encode (2 ^ w) u (fun j => (fun i => if i < l then 0 else if i < l + d then r i else a i) (l + d + j)) =
      encode (2 ^ w) u (fun j => a (l + d + j)) := by
    refine encode_congr _ _ _ _ fun j hj => ?_
    have h1 : ¬ l + d + j < l := by omega
    have h2 : ¬ l + d + j < l + d := by omega
    simp [h1, h2]
  rw [s3, s4, c1, c2, c3]
  have k1 : encode (2 ^ w) (l + d + u) a - encode (2 ^ w) (l + d) a =
      (2 ^ w) ^ (l + d) * encode (2 ^ w) u (fun j => a (l + d + j)) := by
    rw [s1]
    exact Nat.add_sub_cancel_left _ _
  have k2 : encode (2 ^ w) (l + d) r - encode (2 ^ w) l r =
      (2 ^ w) ^ l * encode (2 ^ w) d (fun j => r (l + j)) := by
    rw [s2]
    exact Nat.add_sub_cancel_left _ _
  rw [k1, k2]
  ring

#print axioms encode_mul_const
#print axioms splice
end Uniform2754.LightLaneSplice
