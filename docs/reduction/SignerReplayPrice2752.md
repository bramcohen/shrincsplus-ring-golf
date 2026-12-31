# Pricing selected digests on the actual table

This supplies the averaging step in §§7.8.5–7.8.7. Work at fixed secret
and message. Use the rate R and the larger rational u of
SignerPriceCheck2752.md. The claim is conditional on the installed
cut, cost and sampling statements below. In particular the four fresh
indicator inequalities are separate obligations. A bound on give-up
probability does not supply them.

## History at a cut

Fix scan n and level j. Partition the live event by the ordered
transcript through the cut, including startup and all previous charges.
For every nonempty class F the cumulative fee b, mark, retained failure
list fs and next nonce are fixed. ScanAt.length gives length fs = j. By the transcript counting
argument of SignerCensusEstimates2752, the conditional table remains
a product on unread coordinates. At df3dfa691 SignLogCapScan2752.call
gives SaltWire.index entry h n. By HonestSaltHistory.index it is
stream at the fixed seed reply and counter n. Since n < 2^25, apply
HonestSaltWire.stream_injective with fuel 2^25 to separate every
earlier scan, including across a salt wrap. seed_ne excludes the seed.
The remaining premise is exclusion of message queries from the other
startup and visit calls in the installed comparison. Thus the current
coordinate is unread. Expose its answer a now. For a successful raw
pick, SignLogCapScan2752.history with the bitmap, limits and log
invariants uses select', which is selectPhys by SignLogLoop2752.select'_eq.

For each such F take the uniform mean over a before any selection.
Write α for acceptance, ρ for the three width probabilities, and m_i
for mStrat i in Uniform2752PhysSheet at main 9b5586cc3. Apply
Uniform2752PhysSelect.skip_le, fresh_le, shared_le, nums and strat_le
with this fixed mark and fs. The three bounds are

    Pr(skip | F) ≤ 1 − α + α j/360,
    Pr(fresh with width w | F) ≤ α ρ_w,
    Pr(shared at i with any width | F) ≤ α j m_i.

The second one is an inclusion into the event that the raw pick has
width w, followed by Uniform2752DigestStep.width_law. No conditional
width assertion given selection is used. The third is already a union
over widths. Summing it three times would lose a factor of three.
The classes are distinguished by kind, so the three inequalities can
be used simultaneously even though their right sides may sum above one.

## Earlier failures on this same table

All source references in this paragraph use 7861ba0a8. For every
realization of the current table h, keep each earlier paid failure's
salt, digest, place and stage. The installed visit comparison must
give that failure for TargetStages.visit on h and the current paid
outcome on h. Only these actual executions are compared. No conditioning
on a global good event, resampled startup or terminal outcome is needed.

For selected p in shared stratum i, SignRows2752.shared_upper yields
i < 3 and one record q that failed at index at most i and satisfies
Shares k p q for all k > i. From Stages.compose_eval and Stages.passed
in SignRowsStages2752, q passed all those upper stages. In
SignLogTarget2752 use ok3 for the two visits at h. If i ≤ 1, use
carry3 with Shares 2, then ok2 at this common input. If i = 0, use
carry2 with Shares 1 at that same input and ok1 at the resulting
common input. These are all three cases. The outgoing carry into
stage i need not equal q's. The fresh estimate must be uniform in
that new input. This direct specialization uses none of the remaining
budget fields of ReadyPhys in SignGiveUpCover2752, whose displayed
counter is 26. It applies with the 15-payment cut.

Use the actual paid charges, including repeated calls. The hard HT
prices D₃, D₂ and D₁ cover each stage independently, with launch and
decode charged once as in SignerPriceCheck2752. Logical startup binds
are used only to identify outcomes. They do not add another tree bill
to the physical execution. After the shared prefix, shared_unreached
excludes all earlier reached addresses at indices ≤ i. For a wholly
fresh selection use fresh_unreached for all four. This excludes earlier
visits to those rows. Excluding reads by *other* addresses additionally
requires the query location statements. In particular a row label
cannot certify the distribution of a common unclassified word.

## Conditional cost of the remaining stages

Fix the current digest and width. At every reached fresh stage k let
C_k be the charged blocks, S_k the passing indicator and F_k the
failure indicator. Assume the two conditional means of R^C_k times
S_k and F_k are at most A_k and f_k after fixing the complete incoming
transcript. Use the all-stage surcharge coefficients of
SignerPriceCheck2752. At index zero take the actual width price z_w
in place of the mean z in **both** the ordinary and hard factors.
These bounds must also hold after a shared prefix. The owner cache
bound applies for each such history by SignerCacheBudget2752.

Let v be V at j+1 with V₁₅ = 1. A failed payment contributes at most v
after its cost since it either returns to that level or stops with
multiplier one. The successful output costs at most 154 blocks.
Set Y_{−1} = price(154) and

    Y_k(w) = A_k(w) Y_{k−1}(w) + f_k(w) v.

For stage zero this follows by splitting success from failure. For
the induction condition further on the replies and charge through k.
On a pass apply the bound for k−1 to each outgoing transcript.
The factor R^C_k is fixed there. Sum those terms first, add failures
at v, and take the two incoming means. This proves the recurrence
without independence between a pass and its charge. Use the full
terminating trace from §7.7, with a payment or scan limit exit treated
as stopped. A stopped failure at a limit only decreases its multiplier.
This calculation requires the stage accounting to include all costs
up to the cut except the separate scan and final output.

The upward-rounded z_w of the script satisfies max z_w ≤ 6z/5 where
z = Σ ρ_w z_w. Both owner coefficients are linear in z_w and all
other coefficients are independent of width. Thus each Y_k(w) is
affine in z_w with nonnegative slope and intercept. Its ρ-mean is
the script value Y_k, and Y_k(w) ≤ 6Y_k/5. This last bound charges
shared selections even when the width is completely determined by
the shared address.

## Reconstructing the unnormalized accounts

Multiply the following three bounds by Pr(F) R^b and sum over the
live classes. One scan costs at most one block. A skip preserves level
or stops, and the recurrence check gives V_j ≥ 1. The bounds for the
next quote divided by R^b, each with its own indicator, are

    skip       u (1 − α + α j/360) V_j
    fresh      u α Y₃
    shared     u α (6j/5) Σ_{i=0}^2 m_i Y_i ∏_{k=i+1}^3 D_k.

For fresh apply the per-width joint mass bound to the nonnegative
Y₃(w). For shared the prefix passes pointwise by the same-table
argument and costs at most the product displayed. Condition on that
prefix before applying Y_i(w). Use its maximum over widths and the
joint stratum mass bound. All factors charged before the scan are
still inside Pr(F) R^b. Its sum is exactly weight n j. Empty classes
and zero weight require no division.

For SignLogCapMomentFlow2752 at d4afffb0a choose the displayed skip
and shared expressions as Sheet.skip and Sheet.shared. Set owner j
to u α Y₀, gain r to A_{r+1} and loss r j to u α f_{r+1} v. Choose
inner n j r equal to weight n j times u α Y_r. OwnerCost, ht0 and
ht1 are equalities. The fresh bound proves ht2, the shared bound
proves Replay, and frozen follows by keeping the terminal quote.
The Sheet.step inequality is the rounded recurrence in the script.

This implication closes the averaging algebra only. The live-cut
correspondence, new message position, installed flag comparison,
hard price assignment and fresh physical indicator laws must all
refer to the same trace. In particular the last two cannot be
inferred from a logical failure cover alone.
