# Per-request conditions for all three stopped trees

## Approach

Separate the execution starting at a request from the preceding reveal and
call. A request produces a stopped prefix, its report, and the comparison
of status, trace and next target with the representative and chosen runs.

## Estimate

Add the preceding suffix length to the request budget. For HT2 that
length is zero. For each later tree it is the reveal and advance length of
the preceding layer. This is a conditional accounting identity.

## Proof

Apply the report comparison after concatenating the incoming prefix and
the request prefix. At HT2 use the identity prefix and frame. For HT1 and
HT0 open the preceding ready predicate to recover the incoming prefix,
frame, actual request and selected target. The initial HT2 model ignores
its target parameter, so the parameter zero does not assert a zero
physical target.
