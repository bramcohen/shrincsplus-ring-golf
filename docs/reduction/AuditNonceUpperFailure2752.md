# Upper failure at one completed sign

For 5.1.2.6.4.2.6.3.3.2.3 and its child .1 in NonceCensus2752
at 82f9d3cd9, checking 4.5.7.3 of ReaderStepCensus at 5615f31a7.
The upper implication passes on the completed-visit domain.
Keep the owner comparison (4.5.7.4) as a separate input.

## Exact local implication

In the scope of R9aPaymentChain2752, fix a successful sign on
the installed table, its output buffer and halt T. At each
PaymentsB invocation with this terminal retain the prefix to
the paid x, the continuation to T and the launch d,w supplied
by physicalLaunchGoal. For l,t require

    Payment.Zero x d w l t → W* (address l x.p) y

where W* is the upper row predicate of UpperLaw §4.1 for this
same secret and placement, y the installed table, and address
is the following dependent projection.

| l | failedStage (lowerRow l) | address l p |
| --- | --- | --- |
| ht2 | third | p.2.2.2 |
| ht1 | second | p.2.2 |
| ht0 | first | p.2 |

Keep the sign and placement hypotheses outside this implication.
In particular the whole J block must match, including unused
addresses. If working on the restricted trial, use agreement on
D containing J and the honest sign scope. Agreement on the few
queried packets alone cannot identify two whole tables.

## Proof

Inline launchSplit through Payment.chain. In its left arm keep
the original Zero before projecting Zero.facts. Unpack it as
u,s,c,r,zero. Here c is Chain, r is Search from the incoming
checkpoint through the report, and zero is the returned register
at that report. Search.arrived and c.facts concatenate to the
actual prefix. Deterministic continuation from the paid state to
the fixed halt puts this occurrence in the successful sign, even
if many retries intervene. A judge refusal followed by acceptance
in the same tree is not such a zero.

Induct on c with invariant that the current block is enabled and
its input is the actual one. At top the actual HT3 success,
endpoint agreement and uniqueness of the intersecting cylinder
select that record. Use the actual path and target to enable
ht2. At mid and low keep the HandedAt of the constructor.
Its search and one give a completed parent success, so by the
induction hypothesis its input is the prepared input. The whole
parent table is in this success cylinder. It cannot have been a
singleton without any successful projection. Uniqueness fixes the
record, hence its path and target, and next supplies precisely
the input of the child. This proves the invariant without
assuming that the current child succeeds.

Now r and zero are the completed zero needed by W*. Choose this
same successful sign as witness. The input equality follows from
the invariant and the whole block equality is reflexive at this
table. If the test was frozen before filling, it suffices that
the stored higher successes persist and this failed block is
unchanged. Indeed a recorded success on it would intersect the
actual completed zero, impossible by UpperLaw §3.2, so the
singleton branch froze it. The argument does not require the
failed visit to persist on all completions.

Pass to the failure field using the current table as its own
agreement witness. For any later picked v with addrEq, substitution
in the indicated projection gives the same failed address.
Consequently keep fails and mask_failure supplies the plan's
exclusion. Retain the bank and Back from the original derivation.
This is sufficient at each paying step before from_banked fixes
the winning index. Do not start from the existential conclusion
of paidSplit and try to recover the discarded Chain from an
outcome equality. Its ring branch requires the separate owner
rebase and normalized zero argument. This audit does not assert
that all physical placement and rebase inputs have been formalized.
