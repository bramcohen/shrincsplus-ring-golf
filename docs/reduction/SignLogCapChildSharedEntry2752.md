# One owner input bank for a family of installed tables

## Approach

Fix a header, a place and a reference table u on D. Use the
empty-cache extension of u as the reference hash. Assume the
startup frame, top pair, digest selection and startup choices
for this one reference hash. Take the reached-stage and owner
return hypotheses at the same reference hash.

## Scope of the equality

Changing the table on R D 0 p leaves every query with no row
unchanged. The launch projection asks only such queries, so
the launch state is fixed. The projected owner hashes agree
on the earlier row packets by SignLogCapChildSharedRows2752.md.
This gives one input bank on all live sites, up to search
entry. No equality of the subsequent search executions is
required. The width is determined by the place and belongs
to {16,32,64}. The carry is read from the reference stage
and its bound uses the owner return hypothesis only once.

## Construction

Choose the width, the bank and the bounded carry before
introducing the row replies v. For this v take the tree model
at that width and bank with the numbering followed by the
header cell embedding. The first component of the split of v
provides exactly the answers on these cells, by
SignLogCapChildNamedCells2752.md. Apply the fixed-load prepared
execution theorem to the search obtained for that table,
using the selector lemma at the reference launch. Its two
tree hypotheses concern this v alone. Replacing the reference
launch by the equal launch on the installed table yields the
required start state. The prepared execution includes the
order, prefix, space and cycle bounds. This construction does
not require a property of the tree for all possible replies.
