# The true signing digest on the shared accepted rows

This closes the digest comparison separately from the test
that accepts or rejects a reached paid place. Use the shared
catalog and its actual accepted mask from
ReaderSeededPaidCoordinates2752. Use the normalized seeded
record on the same member.

For a seeded member t, set e = movedRow t and b = seededPaidTag t.
For any default tag b₀ and any suffix, the corresponding
seededCopies tag is b: unfold seededLabel on e and rewrite
seededPaidTag_spec. This uses no choice of an inactive default.
In particular seededCopies_originalAlignment holds for the
record of this b.

Let d be any direct data on these members and f be the owner
inputs. Set d' to sharedData input d f bank Q seededPaidTag
seededPaidMask. Put r = directRows d' bank t, h = ordinaryHash t.
The exact statement is

    r.signing.digest r.menu h = (obsHead e).2.

Apply member_key to the preceding aligned copy, with d' for
its installed signing rows. Its first field gives
(seededRecord b).pair = (memberScan t).getD (0,0).
The right side is definitionally r.signing.pair by scanInput.
This includes a failed scan, where both sides use (0,0).
By definitions, normalizedCarry on (tagData b).raw and
(tagData b).target is the carry of seededRecord b, namely
pairCarry of its pair. The shared_accepted theorem identifies
r.signing.accepted with seededPaidMask b.

From proposal_eq_some_iff, e.raw = (tagData b).raw
and rowSpliced e = (tagData b).target. For each salt/message
coordinate l, apply targetDecoder_splice to those identities.
The observation is therefore targetDecoder at this tag applied
to observedWords a Q e.table l. Since msg l is in domain and
MemberTab.tab t is e.table, this word is h (msg l). This uses
the ordinary table before the dummy splice. By tagData_live
the decision mask is usable, so decoder_pick applies at this
word, yielding the bind on pick and held in Signing.digest.
Rewrite the pair and accepted-mask identities. No assumption
that a digest lies in the accepted part is needed for this
function equality.

When d is seededPinnedData from the posterior row constructor,
the shared data preserve its row game and salt. The corresponding
starts and game fields are seeded_ordered_fields by reduction.
Consequently opening of the actual signing row, evaluated at
its actual digest, equals the lookup of the seeded paid copy.
Use this with the tree, coin and key fields of VisibleOpening.
This is an equality on the shared accepted rows. The older
winnerData definition sets accepted to Wins, and extending the
digest claim to that separate installation would require a
comparison with the actual paid mask.
