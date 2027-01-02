# From fixed records to the schedule exception

Work before the suffix, with a full fixed reply function W on genuine
packets, one selected pair P (including the default case), a partial
map F from layer, tree, leaf, nonce to the examined first query, and
a partial map Y from layer, tree, leaf to the selected 129-bit node.
This is the data interface of ReaderLinks §5. It does not assert that
a particular service implements these records.

Set A = W (merge P), B = W (repeatQ 0 A), C = W (repeatQ 1 B).
The two key nonterminal classes prescribe A and B respectively. A
leaf first class at (l,t,i) prescribes W applied to F(l,t,i,n) if
present, with n read from this query by nonceOf. All other classes
give none. This is a partial function, so two prescribed responses
at one physical query agree. In particular there is no union over
nonces. The nonce-aware classification equations identify these
lookups on actual packets. A prescribed successor matching the
submitted successor forces the submitted intermediate to equal the
specified answer by unpack_payload, including for a different first
query at the same leaf and nonce.

At a leaf repeat use the projection (y mod 2^119, y / 2^119) of
the selected node y if present. For width 119, node_nat and Euclidean
division identify this test with equality of the entire node.
At key repeat 1 use C mod (2^128 / 5). Equality of the submitted
public key to pkRootOf P C implies this test by dividing both
pkRootOf_nat formulas by five since both pkSumOf values are below
five. The converse is not required.

At a fixed installed gate write Read(i,q,a) for the first free
request q at i in the service run, with destination answer a.
By installedAsk_iff and installedAnswer this gives ask i = some q
and tape i = a.toFin. Equal indices force equal queries.

* A Read at a nonterminal with the specified answer gives First.
* Reads of a leaf query and its repeat at the first answer, with a
  selected node match at width 119 and nonincreasing indices, give
  the double disjunct of Inversion. Equality of indices is impossible
  by leaf_steps. The terminal follows by mem_lift.
* Reads of merge and the two successive repeats with a public key
  match and indices not strictly increasing give the triple disjunct.
  The three indices are pairwise distinct by pk_steps.

The exceptions thus need only the actual first reads, the fixed
records and equality to the selected outputs. The population bound
uses these implications on each usable exterior.
