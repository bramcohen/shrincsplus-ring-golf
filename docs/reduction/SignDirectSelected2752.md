# Ignore owner programs on inconsistent digest and place inputs

## Approach

The owner query premise for an arbitrary digest and place need not
hold if the digest cannot select that place. Replace the owner stage
on such inputs by a computation making no queries. The other three
programs are unchanged.

## Estimate

The substitution is exact whenever any mark selects the place for
this digest. It changes neither a paid visit nor the first-pass
estimate used for a selected digest.

## Proof

Selection supplies a witness for the predicate used by the replacement.
Thus the stage records are equal for the current salt and digest at
the current place, in the sense that all four component computations
at that place coincide. Replay for the three earlier stages is
unchanged. Off selection the owner emits no calls, so its location
and message requirements hold vacuously. On selection both come
from the physical owner trace for the matching digest and place.
