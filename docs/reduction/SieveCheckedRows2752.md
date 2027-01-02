# RS-22. Actual row interface at BellmanEnvelope2752 5dda25e64

Use the same Namespace as SieveAdjacent2752 and open BellmanEnvelope2752.
Let gapTicks E k = E (128 - k). Let gapChoices i j P g consist of the
carry from 128 - (g + 1) when g < 128, followed by one terminal
payment (levels i e.2).getD j 0 cast to ℚ per e in P with e.1 = g.
Retain duplicates. Evaluate the rows at scale 1, allowing independent
batches.

```lean
theorem mainH_le_checked (q r : Nat) (caps : List Nat) (h col : Nat)
    (E : Nat → Nat → Nat → Nat → Nat)
    (rows : ∀ i ∈ List.range (1 + min q 33), i ≠ 0 → min i CUT ≤ h →
      ∀ M < 34, ∀ eta < 3, ∀ g < 129,
      checkRow 1 (gapTicks (E i M eta)) (128 - g)
        (gapChoices i (h - min i CUT) (profilesFor q r caps M eta) g) = true) :
    mainH q r caps h col ≤ mainPotential q r caps h col E
```

For each checked row and each member choice, List.all_eq_true and
checkChoice_sound give its evaluated upper inequality. At g ≤ 128,
128 - (128 - g) = g and the scale-one decode is exactly E g cast
to ℚ. Every actual profile e has gap below 129 by gap_bound.
At that gap e survives the equality filter and its terminal occurs
in the mapped list. Its value has the indicated constant and no
further terms. Reflect the rational comparison back to ℕ by
Nat.cast_le to get pay. At each g < 128 the carry belongs to the
first list and its value is zero plus one times the decoded successor.
Both g and g+1 are in range. Reflect this inequality to get step.
Apply mainH_le_potential. There is no obligation at g = 129 and no
carry at 128. This consumes the common checker without implementing
any checker or assuming a separate external coverage proof. Supplying
passing rows for a specific candidate is still necessary.
