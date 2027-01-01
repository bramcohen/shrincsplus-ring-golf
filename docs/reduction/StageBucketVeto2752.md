# Stage product — root append, overflow, veto and miss

Source measurements at 96227071a8 for SignLogHeadChain2752 and
SignLogCapWalkBucket2752, b3a4551ff4 for Uniform2752SignSheet15,
Uniform2752Draw and the moment consumers. Exact finite bounds.
Work on a post-setup cylinder of #599 with the incoming carry fixed.
Use the full exchanged arrays, **without conditioning on success,
absence of repeats or completion of the physical traversal**.

## Root bank

For each child bank use its complete output array in emission order,
including unused coordinates. The pairs (modulus m, per-side cap n)
from stageMod and stageCap are (128,12250), (124,11800), (78,9270),
(90,10988). For HT the residue of a uniform word uses its low 120
bits modulo m. The probability p of a specified residue is at most
ceil(2^120/m)/2^120 ≤ 1/m + 1/2^120. For owner use owner_bal_rsd
at seven bits, giving exactly 1/128. Thus for X the number of that
residue in the bank, independence gives

    E[2^X] = (1+p)^n ≤ (((m+1) * 2^120 + m)/(m * 2^120))^n.

Each slot contributes 1 plus its match indicator. The indicator of
X ≥ 257 is bounded by 2^X / 2^257. Sum over m buckets and both
banks then use pow_le_powerQ with n < 2^33. This is exactly
stageBucketQ, without multiplying by a residue-density correction.
A shorter bank may be padded for this upper bound.

At an insertion relate xs in Chain to the earlier emitted addresses
of that side filtered by the selected residue, in order. Include the
incoming fresh element in the full count. Outside overflow this gives
xs.length + 1 ≤ 256. At the installed register interface the earlier
stored pair of words is (mem p,mem (p+8)), the incoming pair is
(x13,x15). If the low 119 payload bits differ, equality of both
words is impossible when these fields encode the respective payloads.
This gives Different pointwise and hence Accept. Apply WalkBucket.attempt:
the miss disjunct contradicts Accept. The single pointer write is
to the old end slot d, with the low 32 bits of x8. For a fresh
32-bit live node with null link and no aliases, induct on Chain.
Replace nil by cons of x8 followed by nil at x8+28, and preserve
each earlier read by disjointness. Thus insertion is at the tail.
The old order is preserved. To enumerate the opposite bucket, carry
its unconsumed suffix in the cursor invariant. Consuming the head
advances the link by following its +28 field. Only nil permits the
next arrival. This identifies the order needed by the demand
induction of #599 at the abstract list boundary.

## Callback slots

Write x = stageHitQ, a = k131 * nx / 2^144 and r = (nx-screened)/nx.
By the draw pack/unpack count with the legal carry, a is the chance
of any matching draw. Screened draws have probability x, refusals
have probability a r and other answers probability 1-a. In
particular x = a(1-r), with a positive. These calculations count
the low 144 bits, so do not multiply by a second carry probability.

On an array of n independent callbacks let F(n,j) be the probability
of j refusals before a screened draw within the array. F(n,0)=1
and F(0,j+1)=0. Partitioning by the first word gives

    F(n+1,j+1) = (1-a) F(n,j+1) + a r F(n,j).

By induction on n simultaneously for all j this is at most r^(j+1).
At j = 14 round r upward to the next multiple of 1/10^7 to obtain
stageVetoQ. No factor for the number of possible positions is needed.
The probability of no screened word is exactly (1-x)^n by the same
independence. Use the census offers for the ordinary defect and
stageLimit for the enlarged failure comparison at stages zero and
one. Prefix stopping before the fourteenth refusal cannot enlarge
the event of observing fourteen refusals first.

## Scope

These supply the array inequalities for hbkt, hveto and hmiss
under the stated identification of bank and callback slots.
The physical simulation still needs the representation and separation
facts at each append, the cursor transition invariant at each return,
and availability of the requisite arrays through the first stop.
In particular the old bank length bound must not silently be applied
to additional draws after old-profile exhaustion. The enlarged
failure residual of stageBadQ / 8192 for the first two stages and
the full HT shortage comparison remain open. The installed owner
unused-slot example at 6dbb9d3b56 is consistent with this proof:
even an unused coordinate participates in the joint exceptional set.
