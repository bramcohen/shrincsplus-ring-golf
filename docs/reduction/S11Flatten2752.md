# Cost screen for a common flatten induction

In Top2752RecoveryValid and Top2752RecoveryConfluence the two recursive
proofs traverse the same shape. Consider a parameter W : Shape → St → Prop
and P : Heap → Nat → Prop, with the following interface for h and T.

    theorem liftNodes (f j : Nat) (st : St) (H : Heap)
        (hj : 1 ≤ j) (pow : 412 ≤ 2^f*j) (hs : W (shape f j) st) :
        ∀ k ∈ (shape f j).nodes, P (flatten (shape f j) st H) k

Require W to imply St.Wf h T. Require W on a join to imply W on both
children and P at the parent in any heap with the stored parent record
and both child entry lists matching the states. Require W at a tip j ≥ 412
to imply P given the stored tip record. Require P at k to transport
under equality of that record and, only when k < 412, both child entry
lists. These laws follow by unfolding for both invariant pairs, using
streamWf_to_wf for the stronger one.

Induct on f. The power bound makes the base a tip. Shape compatibility
from St.Wf excludes wrong constructors. For an internal node apply
nodes_nodup to separate both subtrees from the parent and each other.
The left child power bound follows by doubling, the right by monotonicity.
After writing the parent and flattening left then right, flatten_root_es
and flatten_outside give the parent premises. For a left node k the
right traversal leaves its record unchanged. Its children also lie outside
the right subtree since dividing each by two gives k and div_desc and sib
exclude descent from opposite siblings. Transport P. Right members use
the induction directly. The root version uses root_nodes_cover (move it
upstream) and the same left transport.

## Decision

Run python3 -I -B docs/reduction/scripts/S11Flatten2752.py with the frozen
signer directory. Digest 527971d5bf298cb313214c9ba5eb2bfb16606933e7b639ca0322dceabaedbc37.
The two stripped proof bodies cost 3560 and 3529 B before local shortening.
Allow 1500 B for the laws and generic signatures, 1000 B per instance
including projections, and 400 B for changed recursive calls. This exceeds
either duplicate body even before binder debits. Keep both proofs.
This is a screening estimate, no lower bound on possible replacements.

| Parent and key | Stage | Owner | Evidence | ΔμG | ΔB | Δs |
|---|---:|---|---|---:|---:|---:|
| 10.9.1 W17.FL | 3 | astra-w17 | S11Flatten2752 shared traversal screened out | 0 | 0 | 0 |
