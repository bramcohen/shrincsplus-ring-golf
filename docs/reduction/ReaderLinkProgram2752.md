# Program scans on the installed domain

Given an OracleComp HashSpec β program p and a table f on D, interpret
p with extend D ∅ f. At slot i return the ith entry of its queryList,
using zero-based indexing. Return none when i is beyond the end or
the entry is outside D. Do not compact the list. Every index below
the scan length keeps its original time.

Agreement at earlier returned cells implies identical requests at i.
Prove the natural-index form by induction on the program. Pure
programs have no requests. At a query q followed by continuation k,
slot zero is independent of the table. For slot i+1 the hypothesis
at zero gives equality of the two answers when q belongs to D.
Outside D both answers are fixed by extend. Apply the induction
hypothesis to the same continuation k at this answer, reindexing
each earlier tail hypothesis j by j+1. Restrict to Fin N to get
a TableScan, even when N truncates the execution.

For setup take a maximum M of the query list lengths over all
basis points and tables. This is finite since the basis and Tab D
are finite and each query list terminates. The used cells are
exactly the members of D occurring in the list. Masking tree cells
outside this footprint leaves every answer in the setup list
unchanged, including queries outside D. By queryList_and_eval_eq
the entire setup list and returned value are unchanged. In particular
this applies to a program computing a public key before the public scan.

For the second program the count covers only its N-slot prefix.
A longer transcript requires a separate proof that the charged
reads lie in that prefix or a valid compression of silent steps.
