/-! UNTESTED. Rounding a buffer end up to a multiple of 8 does not cross the next aligned offset. -/

namespace ShrincsGolf

theorem round8_end_le {base len next : Nat} (hb : base % 8 = 0) (hn : next % 8 = 0)
    (h : base + len ≤ next) : base + 8 * ((len + 7) / 8) ≤ next := by
  omega

theorem round8_ge (len : Nat) : len ≤ 8 * ((len + 7) / 8) := by
  omega

theorem round8_aligned (base len : Nat) (hb : base % 8 = 0) :
    (base + 8 * ((len + 7) / 8)) % 8 = 0 := by
  omega

#print axioms round8_end_le
end ShrincsGolf
