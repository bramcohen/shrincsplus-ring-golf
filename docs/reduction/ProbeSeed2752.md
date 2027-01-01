# A separate seed for each adjacent comparison

In Uniform2754.Menu.Transport.Probe with ReaderProbeFlow2752
at 99dc02949, use the following sufficient condition for the
local premise of [ProbeClasses](ProbeClasses2752.md).

```lean
theorem CanMove.ofSeed {Y Z : Type} [Fintype Y] [Fintype Z] [DecidableEq Y]
    {a b : Y → ℚ} {S T : Finset Y} (p : Z → ℚ) (L R : Z → Y)
    (pos : ∀ z, 0 ≤ p z)
    (left : ∀ i ∈ S, (∑ z, if L z = i then p z else 0) = a i)
    (right : ∀ j, (∑ z, if R z = j then p z else 0) ≤ b j)
    (keep : ∀ z, 0 < p z → L z ∈ S → R z ∈ T) :
    CanMove a b S T
```

Use F i j equal to the sum over seeds of p z when both images
are i and j, zero otherwise. It is nonnegative term by term.
In a row, exchange the j and z sums. Each z with L z = i appears
only at j = R z, so the row equation follows from left. The analogous
interchange in a column uses the single index i = L z and right.
To check support, fix i in S and suppose j lies outside T. At any
seed mapping to (i,j), positive weight contradicts keep, so every
term is zero. This contradicts a positive F i j.

Apply the theorem within the quantifiers c, x, j, u of flow_eM with
S and T the two requests for (j,x j). The type Z and both maps may
depend on these parameters. In particular, the label at y need
not equal x j. Keep the guessed answer fixed at x j. No marginal
condition on the unselected source rows has been used.
