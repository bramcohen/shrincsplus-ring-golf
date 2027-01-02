# Preserve per-frame record budgets during the installed search

Assign each nonroot frame `j` a natural budget `B j`. At a configuration
keep two facts. Every nonroot record list has length at most its budget.
Every nonroot ancestor of the pending frame has length strictly below
its budget. The pending frame is the active frame in seek, tip, row and
matched phases. It is the parent of the active frame in resume, since
the active child has already delivered its output. It is zero at a
stopped configuration, making the strict clause vacuous. The empty
root seek satisfies both clauses for any budgets.

The only additional premise for a step is that, on a seek descent, the
chosen child has length strictly below its budget. `UpPath.child`
shows that the new pending ancestors are that child and the previous
pending ancestors. Descending changes no record count. Moving from
seek to a tip or row also changes no count or pending frame. A seek
that stops drops the strict clause.

A tip or an accepted join inserts one record at the active frame. The
old strict self-bound makes its new length at most its budget. All
other record lengths are unchanged. After insertion the pending frame
is the parent. Each nonroot ancestor of that parent was already an
ancestor of the active child, by `UpPath.of_parent`, and has strictly
smaller frame number than that child, by `UpPath.le`. Its strict bound
therefore survives. A refused join changes no records and stops.

A row step restates the cursor or advances its half-step without
changing records. If it emits a root offer the strict clause drops.
Otherwise the pending frame is unchanged. A resume step first pops to
its already pending parent and then makes a row or root step. It
preserves the same record lengths and pending ancestors. On returning
from a root offer to a root seek, frame one has no nonroot ancestors.
The next seek therefore starts using just the non-strict bounds of the
previous offer heap.

Apply induction over each `SeekStop` using its first-stop index and
native realizations. This isolates the demand proof: at a physical
zero-cursor descent, the residue comparison from the installed
`Front` is responsible for the strict bound on exactly the chosen
child. No global agreement of unvisited words is needed by the budget
invariant itself.
