# Nonfree retained tree queries

Fix an attached menu d with source table h and a gate G. Take
a query q in d.keep whose class satisfies treeKind. By mem_upper
this is a cell of d.upper h, and by parsedK it is not a chain
cell since the chain and tree classes are disjoint. Thus the
upper predicate Presc q is exactly d.fixed q. The upper shape
and shape_disj exclude forms, hence also Gen G.sk.

The menu's four families are disjoint. Decoding q in family
three therefore gives the exact gateAt cell. If q were not fixed,
this decode would witness FreeGate, whence membership in N1 and
N0, and with the preceding exclusion in Nfree. Here one rewrites
G.fams by Attached.families. Thus a nonfree q must be fixed.
TableWord from G.place then gives G.T q = h q at the same cell.

At a nonfree q, no index in the adaptive schedule can request q,
by inN. Consequently dest_same gives the destination word G.T q.
For the concrete draw use attachedExpanded at S.rows, and
Expanded.oracle_eq. Its attached table is the same member
extension used in S.paidAt. Hence each retained tree request is
either free or fixed with the recorded answer. Retention is
essential since otherwise gateOther may return a background word.

For leaf and key packets the class hypotheses follow from
leaf_input, leaf_repeat, classify_merge and classify_repeat.
The remaining policy facts are retention and identification of
fixed addresses in the attached menu, independent of the public
read indices and the table transfer.
