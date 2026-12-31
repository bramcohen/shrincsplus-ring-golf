# Stopping at the first reveal entry

## Approach

Split a successful path at the stop used by the target stage. Its first
piece ends immediately before the reveal. The second piece performs
the reveal and enters the next tree or the ring. These pieces use
different stop predicates.

## Estimate

Removing the first word from each of the three reveal loops leaves
301 of the 304 words. Check that every ordinary successor from the
original set lies in this smaller set. No path can therefore reenter a
reveal header after one ordinary step in a reveal window.

## Proof

Every instruction in a transported path is either in the path and
divider region or in a reveal window. The former excludes all stop
sites. In the latter region a nonempty ordinary suffix cannot end at
any reveal entry, by the successor check and induction on the suffix.
Thus every proper prefix of the path avoids the current stop. On the
reveal side the start PC belongs to the preceding layer. Later PCs
avoid every reveal entry and every failure and halt site, which suffices
for the next stop. Compose the exact interpreter prefixes without
changing the original step cost.

## Memory at the cut

The reveal writes only to its mark interval and the advance changes
at most the pad slot. The retry and saved path words avoid both. Compose
the inverse of this suffix equality with the complete handoff frame
to recover the frame up to the reveal entry. This argument uses only
symmetry of word equality. It does not invert a machine execution.
