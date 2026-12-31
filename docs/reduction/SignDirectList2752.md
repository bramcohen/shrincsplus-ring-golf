# Refusal lists and the four stage retry scans

## Approach

At each stage take the prefix-generated list of distinct judge payloads
in execution order. Test each answer for a matching offer and for
acceptance under the strict screen. Use the existing refusal-list
induction with those predicates.

## Estimate

The transformation is pointwise. The proof uses the list length and
the rejection budget exactly, including the cases of an empty list
or zero remaining rejections. Distinctness is needed for the payload
embedding only.

## Proof

The strict screen can succeed only on a matching offer, as follows
by splitting the decoded word. The unit policy therefore issues on
a strict hit, consumes a rejection on a matching failed screen, and
otherwise skips. These are precisely the three branches of the refusal
list. Index the list by its length and apply the tape induction.
Specialize stage zero also to the existing owner gate and offer
predicates. No assumption is made that the actual signer reaches a
particular list or fails whenever an abstract refusal is recorded.
