namespace ShrincsGolf
theorem round8_end_le {base len next : Nat} (hb : base % 8 = 0) (hn : next % 8 = 0)
  (h : base + len ≤ next) : base + 8 * ((len + 7) / 8) ≤ next := by
 omega
#print axioms round8_end_le
end ShrincsGolf
