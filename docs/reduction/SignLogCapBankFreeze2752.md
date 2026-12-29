# Preserving a directory until a descendant reaches insertion

## Approach

A descendant can write new records in its own pool. Requiring equality
on the whole pool during the descent would forbid such a write.
Separate the fixed set P of legal records from a set A of records
already referenced by the directory at the start of the descent.
The set A may include earlier descendants of those records. It need
not include any cell of the new record.

## Estimate

For each of 128 bucket heads protect its aligned word. For each of
the n old top-level records protect the aligned word at offset 24.
For each of the r records reachable through old tree links protect
the words at offsets 0, 8, 16. The directory base field occupies
one additional word. The bound 129 + n + 3r counts the protected
words before removing duplicates, excluding the separately preserved
opening inputs. A shared subtree contributes its addresses once. No
bound on the number of possible future allocations enters this count.

## Proof

For the physical chain in a bucket assume that the head pointer is
unchanged and that each member's link pointer is unchanged. Induct
on the chain. At a null pointer use the same access proof and zero.
At a nonempty chain the first read still gives the same record.
Apply the induction hypothesis at its link address with the remaining
members. The terminal address and every list position are unchanged.

For each record in the chain, the two label words agree by protection
of the reachable records. Induct on the relation matching physical
addresses with labels, then combine with the previous paragraph.
The bank's height and capacity inequalities and the distinction
between terminals involve only addresses, so all survive unchanged.

For the tree predicate require that every old tree is allocated in A
and that the three record words and opening inputs form a tree frame
over A. Apply the tree transport lemma. The transported allocation
in A implies allocation in P by induction on the depth, using A ⊆ P.
The weaker version with only allocation in P also follows by keeping
the same child words and inducting directly on the old tree. The
directory base field is unchanged by hypothesis. This proves Planted
at the insertion call before either terminal or END is written.

For use with DescendantFrozen, the protected predicate may include
the two head arrays, old record links, the three words of each
reachable record, and opening inputs. Directory base fields are
already among the static words for the selected and peer frames.
The selected side's earlier records are available directly when the
physical address lists are known to be subsets of the earlier
prefix. At insertion itself the selected tail may change. Switch to
the [two-store proof](SignLogCapChildControl2752.md) and the tree frame
for the terminal slot at that point.

## Lean cost

Use one induction on Chain, one induction on the record-label
relation, and one on depth for allocation weakening. Quantify over
a bucket index, avoiding an expansion over 128 heads. Reuse the
existing tree transport once for a generic record. No comparison
of complete memory functions is required. The script exercises
shared descendants, a write to a new record, and the boundary at
which the old terminal ceases to be protected.
