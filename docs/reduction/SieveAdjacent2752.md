# Adjacent gap checks for the main sieve sum

In Uniform2752InteriorBandSieveUpperRef, fix h and col. Use E i M eta g
for the potential at coordinate h - min i CUT. No j table is needed for
a single h. Define mainPotential by copying mainH with its original
cutoff and denominator. In its numerator keep partialRef for i = 0 and
use partialPotential q r caps i col (E i) otherwise.

```lean
theorem mainH_le_potential (q r : Nat) (caps : List Nat) (h col : Nat)
    (E : Nat → Nat → Nat → Nat → Nat)
    (pay : ∀ i ∈ List.range (1 + min q 33), i ≠ 0 → min i CUT ≤ h →
      ∀ M < 34, ∀ eta < 3, ∀ e ∈ profilesFor q r caps M eta,
      (levels i e.2).getD (h - min i CUT) 0 ≤ E i M eta e.1)
    (step : ∀ i ∈ List.range (1 + min q 33), i ≠ 0 → min i CUT ≤ h →
      ∀ M < 34, ∀ eta < 3, ∀ g < 128, E i M eta (g + 1) ≤ E i M eta g) :
    mainH q r caps h col ≤ mainPotential q r caps h col E
```

Every profile comes from a successful filterMap on the reversed gap
list. The map retains the gap as first projection and the original
filter restricts it to range 129. For low ≤ g < 129, induct on g.
Equality uses reflexivity. Otherwise low ≤ g - 1 and the adjacent
inequality at g - 1 composes with the induction hypothesis. In
particular the step at 128 is never used. A piecewise constant table
needs only the transitions where the value changes.

Apply partialRef_le_potential from SievePotentialBridge2752 with this
carry for positive active rows. The zero row and inactive rows give
equal terms. For active rows, adding the same denominator, truncated
subtraction of one, and natural division by that same denominator are
all monotone. Sum termwise. This isolates the two families of checks
needed from RP-2 and makes no bound on the separate short contribution.
