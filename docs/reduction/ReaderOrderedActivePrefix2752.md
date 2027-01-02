# An earlier blocked pick has no active ordered entry

This is the first part of PR #677, also used in PR #683. The claim
is about the cache of orderedData d (offerInputs input f), which
is unchanged in sharedData. Its active predicate satisfies
PrefixMask for every member's issuedSource.

Wins implies activity by wins_active. For the other implication
take p in Before and suppose the cache marks p active. Decompose
Before at its given earlier index k and use Earlier at k,p to get
Blocked. The earlier word a is the answer at k, and its pick is p.
Use Reached.fit's top evaluation and ReplayVisits.makeShot to
obtain a paid x with FirstTrial at a,p.

For any such FirstTrial at a blocked p, HasOffer x is impossible:
convert it to a Shot by shot_iff at the trial's place, then
normalizedShot at x.r gives a successful visit on the installed
trial's original hash. ReplayVisits.notBlocked contradicts the
blocked fact. State this as a reusable local lemma.

Activity at p implies orderedTable p = some e. Unfold the
observed table and use checkedSome to recover the higher
premise of offerInputs at p. Take its paid witness v at p with
EligiblePaid. Use Reached.firstBackground with the fixed gate
and undo packet identity, then EligiblePaid.acrossBank with
v.p = x.p and trial.bank to obtain EligiblePaid for the earlier x.

Use the active cache at x.p (transport from p) to obtain its
observed entry. The actual offerCarry at x.p agrees with
Payment.result x .ht0 by offerCarry_eq. Therefore the start
specification used by offerInputs supplies LocalSeek and High
for this carry at x.p. The start itself is the one in
orderedTable. Generate the examined witnesses by orderedExamined
at this very entry. These fields, input, and higher witnessed by
x give an ActiveObservation at x.p. Reached.activeFirst now
yields HasOffer x, contradicting the local lemma.

No Reached witness at p was used to create the observation. The
Reached witness is the original successful sign after k, and an
earlier active entry would already supply the higher witness
that forces the contradiction. The theorem concerns activity
only. It places no inclusion requirement on acceptedAt.
