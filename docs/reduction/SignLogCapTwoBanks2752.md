# Tracking both owner prefixes

## Approach

Store both sets of directory addresses behind one existential. Keep
cross-directory terminal disjointness explicitly. Orient the pair by the
incoming side, then return to left-first order for the next checkpoint.

## Estimate

For half-step k, the left length is (k+1)/2 rounded down and the right
length is k/2 rounded down. Check every step below 24500. For the
replacement terminal the only fresh condition across the two banks is
that the new link is absent from the peer terminals.

## Proof

A boundary preserves each planted directory without changing its
terminals. Swapping sides reverses every inequality. Split on the one
index changed by insertion to reestablish cross-directory disjointness.
Specialize the length identities by parity.

## Lean

SignLogCapTwoBanks2752 tracks both banks and their trees. Remaining
work for a full checkpoint includes the descendant states and fuel.
