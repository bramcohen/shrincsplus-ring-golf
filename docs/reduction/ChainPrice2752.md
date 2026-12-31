# Charging persistent age compression under the original policy

Use one full state per fine history or register. A coarse certificate
assigns each such state a number by looking up its bucket at that date.
Bucket maps may change at every step. It is unnecessary to compare two
whole matrices or to assume that the worst window stays the same.
Here is a way to price a proposed merge, including any effect on seeds.

## Scalar identity

In Uniform2754.BlockFold after Uniform2754BlockFoldGeneric, index rows by
the date at which they act. Dates increase in physical order, opposite
to the order of application in foldVal. Rational weights include all
scales up to the final invoice ceiling.

```lean
variable {S : Type} [Fintype S]
def spend (w v : S → ℚ) := ∑ s, w s * v s
def sendRow (w : S → ℚ) (M : S → S → ℚ) (t : S) :=
  ∑ s, w s * M s t
def excess (M : S → S → ℚ) (x y : S → ℚ) (s : S) :=
  x s - ∑ t, M s t * y t

theorem charge_age (D : ℕ) (M : ℕ → S → S → ℚ)
    (w f g : ℕ → S → ℚ)
    (flow : ∀ i < D, w (i+1) = sendRow (w i) (M i))
    (exactRow : ∀ i < D, ∀ s, f i s = ∑ t, M i s t * f (i+1) t) :
    spend (w 0) (g 0) - spend (w 0) (f 0) =
      (∑ i ∈ Finset.range D, spend (w i) (excess (M i) (g i) (g (i+1)))) +
      (spend (w D) (g D) - spend (w D) (f D))
```

For any x,y the excess spend equals spend w x minus spend (sendRow w M)
y by distributing multiplication over subtraction and sums, commuting
the two sums and reassociating the three factors. Apply at g and at f.
The latter excess is zero by exactRow. Subtract and telescope by
Finset.sum_range_sub' or induction on D using sum_range_succ. This
identity works for signed data. For an upper bound by a subset of
charges one must also prove nonnegativity of the discarded terms
when subtracting them, or nonpositivity when omitting them from a sum.

## Choosing rows and checking coverage

For Warm take the original policy, including its loose lane, and the
finite reachable closure of its successors. The fine row is push_rim
in [ChainAge](ChainAge2752.md). Combine all terms with the same child.
For Terminal, take one argmax of the exact fine continuation separately
at each entry by exact_selector from [WindowProduct](WindowProduct2752.md).
Use the same chosen rows for the spend calculation on g, even if the
coarse optimizer changed. A single shared choice across all states is
unjustified. If f is itself an upper page with slack, subtract the
analogous excess spend on f as well, by the same telescope.

Independently check g at the seed and against **all** permitted fine
rows by step_iff. For nonnegative rows this gives coverage by induction.
It also makes each displayed charge nonnegative with nonnegative start
mass. In particular an unvisited merger costs zero when all affected
residuals are supported at zero occupancy and the seed term vanishes.
This conclusion uses global coverage and the full set of changed
residuals, including changes at predecessor states. Testing just the
chosen row would fail for two actions paying 1 and 2 when the cheaper
one is selected and g pays 1.

For an exact deterministic coarsening replacing fine values by their
fiber maximum after a step, the new residual at s is precisely the
difference to that maximum **plus** the gap from reoptimizing at the
coarse continuation compared with the old maximizing action. If the
same action is still optimal the latter vanishes. To book μG, subtract
the two original entry ceilings after adding their respective unchanged
offsets and applying the invoice scale. Do this per billed entry, then
sum. Never round the individual residuals independently. This gives
zero for the exact clock and register identities, and permits a priced
fallback where equality fails. The rounded Late recurrence requires
its actual local residuals, including ceilings and pads.
