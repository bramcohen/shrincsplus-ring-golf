# Weighted tail for the failure-log selector

## Approach

Use the reached-class proof of [SignerGiveUpCover2752 §6](SignerGiveUpCover2752.md).
Every occurrence of selection, including the selector inside the repaint,
uses the bitmap and failure log together. Reuse the selector-independent
prefix theorem with that job. The good-key event stays inside the joint law.

## Estimate

A skip has probability at most 1 − 1/120000 up to history length 25.
The excluded mass is bounded by the history length times the largest
last-coordinate mass, since every excluded address shares that coordinate.
Use the retry bound 1/10^10 for a ready comparison frame. With 2^25 salts
and 26 attempts the existing retry polynomial is at most 2^−395. The
terminal probability is bounded by this polynomial times the good-key
probability. No division by the latter is needed.

## Proof

The ready invariant records the actual selected place and failed stage
for every previous retry. On a skip the witnesses remain valid with the
next smaller remaining fuel. On a retry prepend the current witness.
The table and good-key condition are unchanged. The lock grows by the
reached classes of the new record, so agreement on the successor lock
preserves the old prefix and the last step by SelectorReads.move_eq.

For the next-step mean, keep all the old lock and the complement of the
newly selected region. The refreshed digest chooses that region before
the outside repaint. The uniform refresh identity applies at each fixed
history. The lost-key test reads only the base, so its value on the
comparison environment stays fixed. SelectorReads.refresh_eq then reduces
the rates to skips and retries on the comparison frame. The first is a
digest calculation. For the second, a cover of every selected place by
a single visit suffices even when some upper stages are shared.

Apply RetryPrefix.Signing.joint with the actual loaded message, domain
cover, visible message reads and good-key output-none implication. These
machine-specific premises are separate from the prefix calculation.

## Capped execution and checking cost

The 26-attempt calculation above belongs to the earlier selector.
For the capped signer use the moving limit and the 15-payment
potential in [the termination proof](Uniform2754WorkerThreeLogTermination2752.md),
sections 5 and 6. The replay lemmas retain the visit and row addresses
as parameters. A concrete stage model still has to supply the guarded
visit and the execution evidence.

Keep the four row inequalities in `CapRowBounds2752` and import their
proofs in the prefix argument. Use the existing rounded repeated
squaring bounds with 14 or 21 levels. This avoids reducing powers by
one multiplication per offer. The potential argument is induction on
the counter process. It does not tabulate the 2^25 salt indices.
Use the generic prefix and replay lemmas once per stage, with the
history as a variable. The image-specific stage proof then only needs
to identify the same row and common-query predicates.
