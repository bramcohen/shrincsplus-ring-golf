# A synthetic owner return at the same status

Conditional pass on ReaderPhysicalSynthetic2752 at
`eac0ad2db49bb08b4507ec7074e354ba42a30caf` and the completed
comparison in ReaderPhysicalIsolated2752 at `1bc6a3bd1`.
Use the local initializer, actual left bank, common public
answers, gate replay and first-exit exclusion as specified there.
This is a review of the reduction at those interfaces.

## Initial and terminal accounting

FreshCounters in SignLogA5Seek2752 sets count to 1150000 and
the pad word to zero. With 722181 on one side, Held.number
would fail before the first transition. The two fresh starts
have credit 158869778 each by FreshCounters.amount. The left
rank with 40 times its slot count is bounded by 430570489 by
Reserve.initialRank. Within uses the left slot count on both
sides. Consequently both initial allowances are at most

    430570489 + 158869778 = 589440267 ≤ 666311421.

This includes the endpoint debit of the corresponding branch.
The physical prefix from the common post-ring state to the
first seek costs at most 33688579 by Front.actualTrace.
Prepending it to the stated weaker bound still gives 700000000.
The synthetic suffix does not need a prefix from a paid record.

The zero load is the triple with all three words zero. If there
is no local abbreviation for MenuChain.zero, write the triple
constructor explicitly. Track the three lanes of Row2.Lane
separately for each side. At a legal o,i,j the first row index
is 2(4o+2i+j) and the second is its successor, at most
8 times the owner count minus one. MenuData.loads then applies
side by side. Equality at every rank of the two mathematical
vectors gives both quarter roots, including the roots used
on warm hits. This is stronger than equality on present halves
in the saturation argument. No weakening of Paired is needed.

## Branch and endpoint checks

After rewriting the right reply at the public query, split the
two response.casesAt results with the same status, veto and
count tests. Retain both Back zero results before retryOfBack
erases their common caller information. The debit 49 − 45 = 4
is the same for both. A status of four is an intermediate
refusal and needs dryRefused. A resumed search is a continuation,
not a zero endpoint. On a successful callback retain the left
Typed proof from the physical front. The final construction
of the right Typed proof in Cross.offerPair is the part that
uses the second front's isolated bank. The Roots, pairedBook,
left view, both callback frames and success flags required by
ReaderPhysicalPeer are available earlier.

Compare the two left prefixes starting at the same post-ring
state, by prepending Front.actualTrace to the new suffix only.
Use the original receipt's good path and zeroCaller or selected
return to obtain the other TreeExit. Apply exitUnique from
ReaderPhysicalExit2752. A proof of uniqueness only for typed
endpoints would not apply to this zero case. Retaining the
original exit until this comparison is essential.

## Synthetic observations

At the synthetic endpoint j take after = j and kept the filter
of hot slots. Then Returns j holds by reflexivity, including
its roots since pointer reads after. SameFlags.matchesEq uses
pointerLive on the left alone. The right side needs just the
hot equivalence to transport membership. This proves control
equality for the completed visit. An arbitrary synthetic exit
without a left witness has no pointerLive proof from this
argument. The normalized source must still handle such blocks.
