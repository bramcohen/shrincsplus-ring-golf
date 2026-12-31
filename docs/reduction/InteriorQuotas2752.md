# One exact natural quota per pair of width and load

Use the full 75 allowances of [InteriorJointClosure](InteriorJointClosure2752.md)
in load order, keeping its slack. Let cs75 k q be the entry at
3*(q-4)+k.val, returning zero off 4 through 28. Check tickSum by
kernel decision after packing these values into 32-bit lanes, low
index first. The largest entry fits, and this table has sum 2220768243.
It replaces the original BandTicks table only on the new ticket route.

In the namespace of Uniform2752InteriorMembers use

```lean
def denom (k : Fin 3) (q : ℕ) : ℚ := (16 * 2^k.val : ℚ)^q * 2^200

def quota (k : Fin 3) (q : ℕ) :=
  ⌊(cs75 k q : ℚ) * denom k q / W k q⌋₊

theorem quota_iff (k : Fin 3) (q n : ℕ) :
    W k q * ((n : ℚ) / denom k q) ≤ cs75 k q ↔
    W k q = 0 ∨ n ≤ quota k q

theorem total75 : tickSum cs75 = 2220768243

theorem capped_groups (k : Fin 3) (q : ℕ) (cost : ℕ × ℕ → ℕ)
    (cap : W k q = 0 ∨
      (∑ g ∈ (cases selected k q).image (bandKey k q), cost g) ≤ quota k q) :
    W k q * ((∑ g ∈ (cases selected k q).image (bandKey k q), (cost g : ℚ)) /
      ((16 * 2^k.val : ℚ)^q * 2^200)) ≤ cs75 k q
```

The denominator is strictly positive. If W vanishes, the left hand side
is zero and all natural costs pass. A bound by the floor alone would
incorrectly reject cost 1 for zero weight. Otherwise W_nonneg makes W
positive. Move W inside the numerator, commute the product, clear
the positive denominator, and divide by W. The resulting right hand
side is nonnegative, so Nat.le_floor_iff gives the equivalence.
Apply it at the natural sum and rewrite Nat.cast_sum for capped_groups.

Thus grouped_tickets with cs75 and total75.le needs only the existing
paid_of_members bills and one integer addition test per pair. Allow any
assignment of naturals to the groups passing the sum test. In particular
there is no rounding inside a group and no factor 257/256 inside the
quota. The ticket theorem pays that factor exactly once. This isolates
the finite aggregate arithmetic and makes no claim to prove a member
bill or to compute a concrete sum from the Lean physical kernel.
