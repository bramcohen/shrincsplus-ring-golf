# The top computation has no public-key packets

Let NoKey q mean the classification of q is none of pkMerge,
pkRepeat0 and pkRepeat1. Prove QAll NoKey for Top.root scanFull sk.

In the leaf walk a coefficient call has class prf by classify_prf.
Each stepQuery has a circuit header of tag zero, kind zero and layer
three, in both branches. packHdr0_fields gives these fields without
bounds on counters. The merge constant has kind two, the two repeats
kind ten, so the zero-kind header is neither exception. This applies
before any later reduction of the leaf, digit and step indices.
Use classify_mk and classifyWords. Lift these facts through the chain
length, chain list, coefficient sequence, refresh and walk recursions
using qall_query and qall_bind as in SignLogStartupLeaves2752.

The scan continuation uses fullPass. ReaderTopCylinder2752.pass_in
already proves QAll inTop for the two reachable passes, including
the lower bound two on the join index. This bound matters because
the excluded index one can produce the merge header. The topPacket
cases exclude all three key classes. Transport QAll by pointwise
implication using induction on the oracle program. Combine with
the leaves by binding and mapping. A second induction shows every
member of queryList satisfies the QAll predicate.

For a matching key under replay and off exteriorL, apply key_partition.
In the internal case, a merge or repeat cannot belong to the top
list by the preceding theorem and classify_merge or classify_repeat.
Thus the residual witness must be an actual signer query at some
message, at an address different from the canonical address for that
stage. The message need not have been issued.
