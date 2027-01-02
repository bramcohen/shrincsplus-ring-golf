# Use a common successful normalized observation

W21.193 at f60404252 transcribes the successful trace case of
NonceIsolated2752 at 90e738c01 and NonceMixedPeer2752 at a6327dc84
for the two receipt comparisons of NonceOwnerMenu2752. For one
snapshot e : Snapshot p and the ordinary vector L at p assume
for each actual receipt x,v,i

~~~lean
(∃ u b j, Live.PairedHit x u b i j ∧ e = Ordered.endpoint p b j) ∧
  ∀ o t m, e.present o t m → ∀ d, PaidVector p x o t d m = L o t d m
~~~

Here b and the hash used on that side can be local to its mixed
invocation. The first input keeps the endpoint equation of
resultAt. The second uses examinedVector only on this support.
No equation at an unobserved rank is used.

Construct both actual snapshots as in referenceCells. For each
use atEndpoint with the given hit. Substituting the observation
equation equates present and pick to e's. Its after field is j.
Use PairedHit.ownerTrees and ReturnedOffer.ownerTrees to get
TreeEq to e.after. Compose the two paths through this state,
aligning the depth by Shared.place. For every rank in the first
snapshot transfer presence to e and compose the value equations.
Compose the pick equations through e, apply queryOfTree and
ownerCells. This proof consumes an identified successful observation
on each side and leaves its production to the focused replay proof.
