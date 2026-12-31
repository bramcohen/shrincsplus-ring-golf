# Sharing initial scope commands in the signer closure

Use the four-root input of [OwnerReach](OwnerReach2752.md) and
run `python3 -I -B docs/reduction/scripts/OwnerHeaders2752.py manifest BLOBS`.
Only signer additions are priced. Read S as a fixed import boundary.
A joint ordering with new S consumers is still required.

## Ordering and scope invariant

Maintain a set of unseen predecessors for each caller. Initially
these are its internal imports. On emitting a module erase it
from all its callers. By induction each set is exactly the internal
imports outside the emitted prefix. Among empty sets prefer the
longest byte saving with the preceding module, breaking ties by
header list then module name. The script independently checks that
each import is earlier and that no vertex is missing. Contiguous
blocks inherit that order after removing internal import edges.

Within a block read only the initial sequence of complete commands.
For each successive pair use the exact common prefix up to a command
boundary, and only if this includes a namespace. Use no variables
or declarations in this prefix. The intended equality on lists is

    theorem sharedLength {α : Type} (cost : α → Nat)
        (p a b : List α) :
        ((p ++ a).map cost).sum + ((p ++ b).map cost).sum =
          (p.map cost).sum + ((p ++ a ++ b).map cost).sum

Distribute map and sum across append and commute the middle terms.
For longer lists group consecutive identical first commands, factor
each run once and recurse on the tails within each run. A run of
length k saves the first command k−1 times, exactly its contribution
to adjacent common prefixes. Induction on maximum header length
gives the same formula for the whole block without counting a shared
command too often. Ignoring short prefixes can only lower the gross
saving.

Keep the existing namespace closes as needed and drop redundant
closes without pricing them. Wrap a child suffix in a local section
when its options and opens must be popped. In a run of k leaves
contract unary nodes. Each internal node has at least two children,
so there are at most k−1 internal nodes and at most 2(k−1) edges.
Charge 12 B per edge for `section` and `end` with newlines. Split
at adjacent savings of zero. No names or variables may escape.
This proves the text count only. Reject a join with unbalanced
commands, changed resolution, changed instances, extra attributes
or changed elaborated types. Retain all proofs and axiom checks.

## Estimate

Order digest 3b7d3bfc9db135c146cf182403265c819055231240b797902bda5e3b67c6fbd5.

| Modules per block | Blocks | Max raw B | Joins | Saved B after section charge |
|---:|---:|---:|---:|---:|
| 8 | 260 | 184499 | 507 | 141471 |
| 12 | 174 | 221356 | 523 | 147517 |
| 16 | 130 | 268801 | 541 | 152083 |
| 20 | 104 | 281496 | 546 | 154029 |

Prefer 16 to leave 90 entries beyond 780 + 130 for directories
and other additions. Reserve 52083 B for rejected joins, splits
and changed headers. Target 100000 B at 0 μG and zero CPU credit,
high risk. Keep imports charged separately at original size, with
no credit here for pointer comments or bundling. Recompute if the
signer closure changes. No conclusion about the whole graph,
memory or time follows from this internal topological order.

BLOBS is the [signer source directory](OwnerReach2752.md).
