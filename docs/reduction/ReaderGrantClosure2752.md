# From recorded releases to the final helper closure

Use the service rule in ReaderServiceRule2752 and the strict prefix
in ReaderInstalledHistory2752. Write table P es p for the set of
tickets b such that Entry.issue m (some (z,y)) payload occurs in es
and Draw2754P.read P y = (p,b). In particular payload may be none.
For o = opening d r T the table of

    (Panel.strip (history o back es)).map unpackEntry

is exactly routed d r T P es p. Rewrite strip_history and unpack_record.
Both implications are List.mem_map. In the forward direction cases on
the source event exclude reads, and constructor injectivity gives
the opening equality. The reverse uses the same issue and payload.

## Round invariant

For any helper function a and tier k let G n j i e be the following
finite-round predicate. At zero nothing is available. At n+1 take the
union of G n with the following four sends.

1. A helper's mate at row j ≤ 45 and exactly mateDeg a h j.
2. Its terminal active at row 45 and exactly leafDeg a h.
3. At j,i,e if G n j i (e+1).
4. At j < 45, site i, degree A j if G n contains both zeros at
   j+1, step i false and step i true.

Then G n j i e implies Mem k a A j i e. Prove first that decreasing
the degree of a Mem proof preserves it. Cases on InC keep every
witness and child proof and compose the outer inequality. Now induct
on n, applying the corresponding constructor at equality and this
weakening at unary steps. In particular any round used by a finite
implementation is sound without a bound on the number of rounds.

Take a to be the subtype projection of the table above. Rewrite the
table by the first equality before specializing the round invariant.
For es a suffix of allEvents, routed_mem transports the result to
the gathered tickets of the final historyCore. This gives the actual
availability implication for strict reads. It applies to quarter
coordinates at degree e, half coordinates at f+1 and deep coordinates
at their real degrees. It makes no grant claim about the fixed half
zero. Only soundness is used here, not a saturation time estimate.
