# Physical first-date rates

Use the same menu per flag as JointWindow. For entering count n read the
uncompressed vector wmix of upperRef at the actual front rate, defaulting to
the empty list on failure. Divide coordinate d (default zero) by 2^231.
Call this function sieveRate. Write tariff q m b for the table f ↦
sieveTable q b (m f).

```lean
theorem sieveCap (q b n : ℕ) (m : ℕ → Menu) (f d : ℕ) (hn : n ≤ before b) :
    sieveRate q (m f) n d ≤ quote (tariff q m b) f (index b n) d
```

Apply first_lookup to sieveTable_eq. The rate at n lies between the two
endpoints, hence keysLookup identifies mixAt with the uncompressed wmix.
The success equation removes the empty default. The pointwise domination
in first_lookup survives casting and division by the positive denominator.
All entries are nonnegative, even outside the 13 columns.

For a filled input p at b = c.2.2/4, use B = matrixBlock c (fill q c a m) b.
The exact physical conclusion for X finite, g : Program X, s : X is

```lean
PhysicalDate phys (quote (tariff q m b)) p g addr b s
```

given b < 11, addr b s = ⟨0,fi.f,n⟩, fi ∈ B.flags, distinct source labels,
n ≤ before b, a PhysicalStep for each ChangeSource with weights w and
the upper inequality g.w b s x ≤ scale b n * mixture (alternatives p b fi)
(sieveRate q (m fi.f) n) w x for all x. Use atBlock at 10-b.
Both maps preserve the label so distinctness passes to B. The first bit
is true by construction and before is at most 28. Apply PhysicalDate.first
with sieveCap. The step and upper inequality are still genuine obligations.
