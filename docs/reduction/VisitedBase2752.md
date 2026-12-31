# Use the landed child modules for visitedUniform

At 2033e2717 the recorded reader proof depends on seven modules
absent from that revision. They supply the child packet, join,
lists, tip distinctness, physical rows, physical root and
normalized owner. All seven are available at 7e431e944.

Use 7e431e944 as the integration base. Retain its sources at
every shared name. Resolve Uniform2752ReaderVisitedUniform by
following imports, selecting an existing source from 2033e2717
only when the base does not have it. This selects 196 additional
Lean modules including the root. Use the queue's existing extra
sources for generated dependencies. Do not copy those into git.

The theorem at the root has the same statement and term. In its
local context, the key membership implication is

```lean
have hb := (log_book_sub a).trans domain
```

For a query with first coordinate zero, Bank.included places it in
the book and hb places it in D. Thus the final argument of orderOwner
is supplied by the function

```lean
fun _ h => hb (_root_.Alias29.U2754.Images.Bank.included h)
```

Combine the three components of visits.records into RecordedZeros.
The recorded top, suffix and branch facts supply the three physical
row obligations. Use orderOwner as above and the decision rows
from the four original suppliers to invoke physicalUniform.
This leaves the same existential conclusion of a LogReader
satisfying UniformRows. No new hypothesis or proof is introduced.

The older child import experiment at a53fbf79a is already superseded.
In the four clients After, AtRow, Batch and RootDraw, the landed
sources differ only in import lines. Keep the landed versions.
This source repair has no effect on the isolated swap decisions
of WritingPlan2752. It carries no build or timing credit.
