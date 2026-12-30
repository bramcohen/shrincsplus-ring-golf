# Independent checks of the last turn and search length

## InteriorHistory §8 at a885868dd1

Verified for a fixed summand under the separation premises of §2.
Write c for the first column bit, d for a fresh fair bit, and t for
the appended turn. The output pair (t, first guard bit) is (c,d)
on U and (d,c) off U. Both maps permute the four equally likely
inputs. Deleting the last tape bit and reversing this permutation
recovers all inputs, since the owner, earlier tape, second bit and
other data pass through unchanged. The product of these inverses
on helpers, extended by identity on the target, gives the inverse
of HistoryTurn.augmented. This also works for no helpers.

The order of quantifiers matters. With one helper, choosing membership
in U iff c is true would give P(t=true)=3/4. Here U depends only on
the assigned contact list. For labels in U the column tests ignore c,
and for the others no prescribed turn reads d. Thus a pointwise cover
that uses the original bits remains valid for every d. Averaging over
all d contributes a factor 2^q to both count and denominator. Transport
to the rectangular output and sum first over guard data, obtaining
avg A times avg C without a sign assumption on either function.

In HistoryProduct.positive_product, vector_bound first removes the
vector coordinates. For each outside value, the injective label maps
can change but their vector averages are constant. Their product V is
nonnegative by nn. Hence replacing avg rest by the tape comparison
preserves the inequality after multiplication by V. Intervals.sep
makes all pairs (label, start + offset) distinct, so the tape mean
factors into the stated means, including empty intervals. The factor
for turn 44 on U occurs once in that product. An extra column half
would already be wrong for the single test c=true with trivial guard.
The theorem takes the two pointwise covers as hypotheses. Applying it
to an actual history still requires proving those covers.

## Search length

Checked the proposed potential against SignLogHeapSearchDet2752 at
3015b148f. Use integer arithmetic, F the remaining nonroot slots and
D the floor binary logarithm of the active index. For a realized
pre-stop edge write the drop as

    6(F − F') + 3(D' − D) + φ − φ'.

The phase weights in order are 3 for seek with nonzero cursor, 1 for
seek with zero cursor, 2 for row, 1 for matched, 5 for resume and 0
for tip and stopped. The following table gives lower bounds.

| Edge | Slot term | Depth term | Phase term | Drop |
| --- | ---: | ---: | ---: | ---: |
| seek to full stop or tip | 0 | 0 | 1 | 1 |
| seek to row | 0 | 0 | 1 | 1 |
| descent to seek | 0 | 3 | −2 | 1 |
| row to advanced seek or matched | 0 | 0 | 1 | 1 |
| root row to stop | 0 | 0 | 2 | 2 |
| matched failure | 0 | 0 | 1 | 1 |
| matched insertion to resume | 6 | 0 | −4 | 2 |
| tip to resume | 6 | 0 | −5 | 1 |
| resume to advanced seek or matched | 0 | −3 | 4 | 1 |
| resume to root stop | 0 | −3 | 5 | 2 |

SeekCase requires a saved cursor for row. Descent can uncover a saved
cursor in the child. Both rowNext and rootNext return to seek through
advanced, clearing the cursor even after a pop. Insertion uses strict
room and increases exactly one nonroot length, including twin cases.
A positive index A has children 2A and 2A+1 one level deeper. A pop
has A ≥ 2 and removes one level. Other edges preserve depth.

Summing up to the first stop gives n ≤ 6F₀ + 3 + 30 because Fₙ ≥ 0
and Dₙ ≤ 10. The last bound follows from the active bound before the
final edge and the table, since no terminal edge descends. It cannot
be inferred from a vacuous stopped shape. The restriction to pre-stop
edges is essential since a stopped self-loop has drop zero.
