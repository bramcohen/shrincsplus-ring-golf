# From a reached paid request to coveredRecord

Strengthen paid_record_with_rows internally to retain the witness
discarded by the old existential. For the same qs and b return also
states a,z and lengths n,m with Prefix image x.h (stop l) u a n,
TracePrefix x.h (stop l) a z m qs, and n+m ≤ allowance l.
The old theorem follows by forgetting the additional witness.

In the successful branch use the existing FinishRun.path for the
seek trace, so m = kRun. Compose the entry, builder and setup
prefixes to reach a. The exact n is kPre + (4 + kBuild) + jSetup.
Taking all three variable costs zero already distinguishes that
sum from kPre + kBuild + jSetup. Retain the second conjunct of
SeekEntry.caller. It bounds the setup allowance plus roundRoom
by Offers.blocks + Offers.ordinary. Combine with setupSeek and
the bound from FinishRun.path. The builder remainder costs at
most leafSteps. Thus n+m plus the path cut cost, bounded by
684 * depth x.p l + 682, fits kPre + reportSteps l by request_room.
Entry.pre puts this within allowance l, itself at most CYCLE_LIMIT
by cases on l. The same calculation absorbs a four-step miss
instead of the path cut. Apply it also to paid_separate on the
replayed entry. The request_room inequality mentions reportSteps,
so apply the allowance comparison at entry rather than unfolding
allowance inside request_room.

Define admission of u with budget K for a signer message to mean
every query in execute K u is in the actual signing program.
The initial state is admitted at CYCLE_LIMIT by expanding the
program. A stopped Prefix of length n preserves admission at any
remaining budget m with n+m ≤ K. Apply stoppedQueries at K and
evaluate Prefix at zero to identify the continuation state and
the consumed n steps. Use more_fuel to raise m to K-n. Likewise
a TracePrefix of length m is included in execute m by taking
its zero continuation and the left summand of stoppedQueries.
Consequently admission of u at allowance l puts every member of
qs in the signing trace. For each occupied seenMap cell, expanding
the conditional gives membership and its actual answer, exactly
coveredRecord when x.h and x.sk are the installed values.
Admission is a reachability premise. An isolated Entry by itself
does not establish reachability from the signer initial state.
