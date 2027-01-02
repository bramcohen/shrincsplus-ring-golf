# Threading the canonical carries through the actual upper chain

This specializes ReaderCanonicalPaidStep2752 to PR #682. Fix the
paid call x, Launch x d w, its RingBackground raw H x and a
canonical table Y. Require the endpoint words at every tree used
by the call (HT3 and its three lower builders), and equality to
x.h on the corresponding four cylinder blocks.

For layer l let L = (layerNumber l).val. The three rows have
the following coordinates.

| Layer | Representative | Previous record | Carry index | Output index | Next record |
| --- | --- | --- | --- | --- | --- |
| ht2 | (0,0,0,p.2.2.2) | rec3 | p.2.2.2 | p.2.2.1 | suffix.prev p.2.2 |
| ht1 | (0,0,p.2.2) | suffix.prev p.2.2 | p.2.2.1 | p.2.1 | branch.prev p.2 |
| ht0 | (0,p.2) | branch.prev p.2 | p.2.1 | p.1 | rec0 p.2 |

Here p = x.p. Step.tree equals treeNumber p l in each case
and the representative and p give the same addr at rowIndex.
The vector element at the output index is the selected row
because its value is Attached.Route.row p l. These identities
follow by reducing the definitions in the three layer cases.

At the top, readTarget at the entry is readTarget w by
Entry.prior. For the two lower entries the first disjunct of
Entry.target is impossible, so the entry word equals the target
Payment.input x l. Define incomingTarget accordingly. Given a
previous record o and incomingTarget equal to outCarry from o,
use Entry.canonicalBuilder to identify the tag t. Step.row_at_prev
and next_at_prev express W and the next record using that t, the
previous carry and Y on the representative's block. Thus the
paid transition from a HandedAt gives the next record, excludes W,
and sets its output-index carry to the handed target. A zero Search
at the same inputs establishes W directly.

Induct on Payment.Chain with a previous record at its input,
the specified incomingTarget and absence of W at preceding layers.
The top case uses canonicalFirstCarry and newCT 3 = 55304.
At the mid and low constructors use the handed transition of the
preceding layer. Its next record and output index are the next
constructor's previous record and carry index. The handed target
is exactly Payment.input of the next layer. Keep the preceding
zero exclusions.

For Payment.Zero apply the zero transition to its supplied Search
using the chain invariant. For RingCut apply the handed transition
at ht0. Its target is (Payment.result x .ht0).2.2. Its next record
is rec0 p.2 and the successful value rewrites the map/getD in
(Uo₀ hb C).t p Y. This gives the actual owner carry and absence
of all three upper W predicates. The owner exit test is separate.

The statement requires full blocks as inputs. They use DirectGate
and preservation of unclassified coordinates in the installed
specialization, independently of the induction.
