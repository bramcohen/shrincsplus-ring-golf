# Retain the chronological offer list of each actual lower search

The paired lower search already factors each round into the exact native
seek trail and, if it reaches the root, one offer request. Retain that
factorization in its result. A missed seek accounts for its entire raw
trail and records no offer. A final callback records the seek trail and
its one offer. After a declined callback, record the same prefix and
continue the witness from the hit heap, which `repeatAt` preserves. Use
the same credit induction as the paired search. The older interface is
its projection, so model synchronization and existing trace accounting
use the same physical run.

The retained offer list contains its physical hit states and their logical
heaps. Starting with a root-child value invariant, prove by induction
that every listed hit has that invariant, strictly advances the starting
root position, and extends the starting root-child payload lists. For the
first hit these are the native seek lemmas. For a later hit, compose
strict root progress and payload extension through the previous hit heap.

The chronological list is pairwise ordered by strict root progress and
payload extension. In the step case, the induction invariant through the
rest of the tape compares its first hit with each later hit, and the tail
already has the pairwise property. Compare each such pair using the later
heap's payload uniqueness. Equal offer packets would identify the same
two ordered ranks, which contradicts strict root progress. Hence the offer
query list is duplicate-free. This result counts and separates the real
offer requests in that continuation, independently of whether nonroot
requests are fresh.
