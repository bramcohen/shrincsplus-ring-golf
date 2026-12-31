# Comparing two retained heads at one ticket

This is a conditional reduction for 5.7.4. The concrete hypotheses
on the two executions are listed below. The remaining proof must
produce these hypotheses from the installed law. All names refer to
the nonce branch at 16bdc0301.

## A smaller comparison

Keep the binders through Shared in Source.HeadAgreement in
[ReturnBytes](../../src/Uniform2752NonceReturnBytes.lean). In its
conclusion we can replace the last field of Receipt.Fields by equality
of the 36 **encoded** path coordinates at the common profile k. The
following is the proposed intermediate statement in the namespace
of [ReaderFieldsAgreement2752](../../src/ReaderFieldsAgreement2752.lean).

~~~lean
theorem Agree.packedAt {u v : Reads} (h : u.Agree v)
    {o p : Opp} (k : Fin 4) (eq : o.fields k = p.fields k)
    {z : Bytes 2752} (ok : render k v.array p = some z) :
    render k u.array o = render k v.array p
~~~

First compare render k u.array o and render k u.array p. Split on
Ranges u.array in the definition of render. In the negative case both
sides are none. In the positive case rewrite eq under head.attach.
The second comparison is Agree.packed with both opponents p and
pointwise equality by reflexivity. Thus one successful payload suffices
for the range check. Apply this to the two receipts after rewriting
Shared.profile, then use both payload equations and injectivity of some.
The fields of Reads.Agree other than salt and root are
supplied as in Receipt.Shared.reads (there are seven remaining read
families). Salt and root come directly from Shared. Keep the original
stronger Fields if all the raw values can be recovered.

For the last comparison, by funext and Fin.ext it suffices at j to
compare pathQuotient (pathMod k j) on the two selected sibling values,
by [Wire.pathField](../../src/Wire2752Sig.lean). On each side apply
r.source with the corresponding earlier.source_at. The selected node
exists even if its value is zero. Split by the source relation into
top, lower and owner. Use the common profile cursor counts in
[ReaderFieldsRender2752](../../src/ReaderFieldsRender2752.lean) to
align the segment and the same local index in both executions.
Within a segment compare the physical source identified by the two
path selections. This last comparison is an input. The strict version
asks for the same two-limb value at that source. The weaker version
may use the quotient directly and never infers equality from a modulus.

## What to obtain from the two traces

Let u and v be the two OwnerCodec.tip states in Retained.reads.
Use [collect](../../src/ReaderFieldsSources2752.lean) independently
on the two inputs. In particular the callback answer at the winning
mark is x.h (query s), which need not be the accepted message digest.
All addresses below are evaluated in their own state.

* **Saved data.** Apply Front.callbackTrail to each Front and Held.
  For upper slots use callbackPairAt at each parent with a common
  completion argument and selectedWords only on the chosen digits.
  Apply upper_pair. For lower slots use two LowRun witnesses at a
  common model entry and the same profile, with equal oracle replies
  on the intersection of their query lists. Then saved_pair gives
  equality at exactly 1, 4 through 47 and 69 through 133. Apply
  congruence of BitVec.toNat. The HeadTrail witnesses returned by
  callbackTrail may be fresh. The result concerns only the two memory
  functions at the callback, so no equality of Prior proofs is needed.
  Supplying the common entry and the intersection law across keys
  remains necessary. An equality theorem for a single key does not
  supply either premise.
* **Left.** In each tip take the half sibling of register x17. Match
  its logical child using the chosen side and the stored opposite
  link. At the two resulting addresses compare offsets 24, 32 and 40
  in order. Expanding Opening.record gives equal Records, hence equal
  bytes and equal left values. No equality of numeric pointers is
  used.
* **Right.** First follow the chosen half link in each tip. Now take
  its quarter sibling. Compare the same three offsets there. The
  chosen-half match and the quarter-sibling match are separate
  requirements even if the two links in a node alias.
* **Winning bank.** Compare the callback query operands, then its
  answers using the recorded tag 4 rule. For each j : Fin 21 this
  identifies decoded answer j. The offset is
  24 (54 j + (53 − decoded answer j)) from 0x800000, using natural
  subtraction. Compare words at that offset, offset + 8 and offset
  + 16 in the two tip states. Unfold Reveal.lowerValue, then apply
  bytes and toNat. Only these 21 triples are needed.
* **Leaf nonces.** Compare the depth-zero chosen records of the three
  lower paths, in wire order ht0, ht1, ht2, by their links from each
  first state. For each pair take Lower.nonce. The fourth comparison
  uses HT3.nonceValue at the common top index in the two d states.
  The four clauses of HeadTrail.nonces yield the result by toNat.
* **Ring nonce.** Follow both chosen links. Compare getWord32 at
  selected quarter + 48 on each side, then apply toNat. An equal
  sibling record alone leaves this word unconstrained.
* **Leaf labels.** Compare Lower.label on each of the same three
  pairs with its own first state. Compare HT3.label at the common top
  index in the two d states. Apply division by newCT i.val in each
  of the four cases. These labels come from the opposite child, so
  equality of the nonce alone cannot establish this comparison.

These implications are just substitutions into
[Retained.reads](../../src/ReaderFieldsRetained2752.lean),
[HeadTrail](../../src/SignHeadValues.lean),
[Opening.record](../../src/SignOpeningCode.lean) and
[winningMark](../../src/SignOwnerWinning.lean).
The outstanding simulation must identify the paired physical cells.
A route is to index the replay by logical selected node and the
direction taken at each step, carrying only its two links, the
selected nonce, the opposite record and the named winning triples.
When a store touches one of these offsets, identify its last writer
on both paths. Otherwise use the two frame equations separately.
Comparing the whole heap would also compare stale unused records.

## Different messages and different digests

For two messages m and n with the same issued key q, use Receipt.At
twice and Receipt.At.shared. The two digest words agree by Fin.val
and BitVec.eq_of_toNat_eq. Rewrite Paid.rowIndex by its definition
ownerRow x.a (profile x.p) using Shared.word and Shared.place.
Thus both owner entry specifications have the same row even if
m and n differ. The salt starts and earlier payment indices can
differ. Use the reached paid inputs separately, then remove startup
from the LowRun comparison. Common post-startup queries must be
proved independent of the message or be answered equally. In
particular the agreement supplied by common_except_seed requires
a proof of its exceptional-set premise. Permission alone excludes
the message query, without excluding every seed touch.

For 5.7.2.5 distinguish the two actual outputs from the normalized
visits. In ShotTransfer, the left and right FirstTrial predicates
both receive l.x.a and v.place m z from the source receipt. No
comparison of offer answers at two different accepted digest words
is needed there. For two distinct digests selecting the same place
in the physical selector, the separate common-demand comparison of
[ReaderPhysicalSupport2752](https://github.com/bramcohen/shrincsplus-ring-golf/blob/83b7932f81c4c039ac741ec603a5b171e109925b/docs/reduction/ReaderPhysicalSupport2752.md)
is still needed. It compares the control information at shared
demands. It gives no equality of returned signatures across tickets.

## Column caution

At 5.1.2.6 the law must account for the concrete source used to fill
the prescribed cells. A single bit suffices to see the problem with
identifying two independent copies. Give the tagged bit and a fresh
pool bit the four equiprobable pairs 00, 01, 10 and 11. Both marginals
are fair, but the equality predicate has probability one half. Setting
the second bit equal to the first changes this probability to one.
A table capacity inequality alone does not validate this substitution.
One must prove the joint law of tags and the table actually used by
the service or change the producer and re-establish its projections.
