# Ordered cache stability under ordinary overlays (R.14.1)

Carbon3GoodAtNormalizedR54 §7.2 at c9405c9dc3 gives the decomposition.
Two qualifications matter. As in NonceOverlayCarry2752, the shifted
ordinary hash need not satisfy Keeps. Also fixedTable equality away from
the mask requires salt agreement. Consider a replicated row with equal
ordinary tables and all the listed seed, input, release and owner fields.
The new member may have signing salt one at a message where the old
salt is zero. Even a condition on the new ordinary table relative to the
old gate imposes no condition on the new signing salt. For a genuine salt
query in D, Gen excludes it from both masks and installed_salt gives
different values. The following result stops before that assertion.

Let f be any OwnerInputs, d any DirectData, o = orderedData d f and
rs = directRows o hb. Let t and v be members with equal seeds, equal
start and higher functions, and new ordinary hash g agreeing with old h
on D outside the original directPlan mask for t,i,j. Then

    orderedTable d f v = orderedTable d f t.

Moreover for any p and snapshot r with orderedTable d f t p = some r,
the ordinary vectors at v and t agree on every present rank in r, at
all eight steps. If the one and two functions also coincide then

    orderedCache d f v = orderedCache d f t
    o.quarterExam v = o.quarterExam t.

The hypotheses on start and higher for offerInputs are supplied by
NonceOverlayCarry2752 and raw equality. NonceWinnerColumns2752 identifies
the actual winner mask with this ordered mask.

## Passing reads through a completion

Use H from NonceOverlayScan2752. It satisfies Keeps and for every q,
H q = h q implies g q = h q. For any fixed zeros z, the same implication
holds pointwise for focused p z: at a canonical quarter query this is
the implication on its redirected address, at a public or low query it
is the implication on that query and elsewhere both values are zero.
By readDeep for H followed by this implication and labels_eq,
U S g = U S h. Therefore ordinaryZeros S g p = ordinaryZeros S h p.
The latter also equals physicalZeros sk H p by actualZeros, siteZeros
and the attachment. We make no statement about physicalZeros sk g p.

For a present examined rank, use visitedRank with readMiddle and
readExamined transported by the implication for H. This gives vector
agreement on the entire rank. For an active snapshot, orderedExamined
provides these hypotheses. Apply replayAllowed to its old successful
observation. The upper test follows from checkedSome. Public queries
agree by DirectGate.read and the implication, and dependencies agree
by focusedRank followed by the focused implication with the common z.
Hence the new observation is the same success. At an inactive place,
inactiveFocused applies to H because the extra recorded cells supply
RecordsLeaf. Use the focused implication on every query and focusedVector
to get the whole new vector, and then the exact observation including
failure. This proves the first two assertions.

## Projecting a partial vector comparison to the whole cache

For the common table R each successful snapshot is Covered by orderedCovered.
For lookup at a slot outside every packed owner both sides give the empty
result. At a packed owner, use lookupAt, case split on R p, and use
observeEq on success. For linkedPair, keep each witness. Its two tip
values are read at child sectors at step seven, and Snapshot.presentBranch
supplies membership at each child. Thus linkedPair is equal by function
and proposition extensionality. After substituting the common lookup
and linkedPair functions into the definition of cache, all dependent
index lists agree and the two read functions agree by assumption.
Finally quarterExam mentions only the common active predicate, table
and ordinary zeros. No equality of unexamined active ranks is required.
