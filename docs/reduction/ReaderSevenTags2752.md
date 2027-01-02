# R.13.8.1.u8 and CERT.ASM.u15 — independent tag budgets

[Reader count criteria](ReaderSeededQuotas2752.md)

## Approach

Split the installed row-seven test by the visible tag of the paid copy.
Within a tag the answer table must still be shared by every copy.
The same desk key under distinct tags has independent capacity because
the global key is the pair of the tag and the desk key.

## Estimate

Estimated implementation cost is one reader module and a certificate
corollary. The following constants are exact, measured by reading
SevenAllocation in ReaderInstalledSevenMisses2752 and count_at_eq in
ReaderWeightedExceptions2752. The row is 7 and the total allowed loss
is B = 6 (Q − 6) M with natural subtraction, where M is the cardinality
of the installed space at Q − 6. There is no rounding or extra loss.
No build time or memory measurement is claimed.

## Worked argument

Let t(i) be the tag of copy i and J the image of t on all copies.
For a table U indexed by desk keys, charge i zero if it is terminal
or has an eligible answer selected by U. Otherwise charge its full
launch multiplicity. Denote this charge by c(i,U). Set
C(b,U) = ∑ over i with t(i) = b of c(i,U).

For a global target V write V_b(k) = V(b,k). Expanding copyCovered
shows that the test for i only reads V at (t(i),k). Thus count_at_eq
and the partition into fibers give exactly ∑ over b in J of C(b,V_b).
The global capacity test is equivalent to the local test on every V_b.

Given a feasible global allocation use allowances h(b) = C(b,V_b).
Conversely, suppose the sum of h over J is at most B and for every tag b
there exists a locally admissible U with C(b,U) ≤ h(b). Choose one such
U_b per tag and take V(b,k) = U_b(k). The fiber identity and termwise
inequality give the global bound. Tags outside J cost zero and need no
budget in the sum. The forward construction also handles empty J.

Substitute this equivalence at the exact replay data of replayOfRows.
The local allowances and witnesses remain a gap, as do the row inputs,
policy, edits, occupied widths and tails, and ledger tests. This result
does not independently establish the certificate.
