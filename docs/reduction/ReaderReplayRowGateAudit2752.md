# R.13.8.5 and R.13.8.7 replay and row gate audit

**Verdict SOUND by source inspection for the stated lemmas.**
I checked `ReaderSelectedReplay2752.selectedReplay` at
`8090c78102` and `ReaderRowGate2752.row_families`,
`row_columns` and `usable_columns` at `e6291aba1d`.

## Selected replay

`Selected h v l n p q t a qs` contains a prefix execution and
query trace for the same initial state, endpoint and length j.
Its other fields are the allowance bound, terminal PC, hit
register and saved path inputs. Those fields depend on the
indices and state, independent of h.

`Issue.replay` uses agreement on exactly qs to reconstruct the
prefix and trace under g. In its hash step, this agreement is
used at the current trace head and restricted to the
remaining calls. The ordinary step has no hash reply.
The reconstructed prefix retains both endpoints, length and
query list, so all other Selected fields directly reconstruct
the target. This is a supplied-trace replay result. The
cross-column `resultAcross` still needs to supply query
agreement for the appropriate executions and any separate
result comparison.

## Row fields

In `Common.atCell` the grid location decomposes into an
exterior and a column key. The first location equality
identifies that exterior with the given row. The gate
constructor's family projection comes from `gate_families`
on the gate at that exterior and its actual column word.
Taking the family construction along the exterior equality
gives `row_families`.

`row_columns` compares layer, families and background by
identifying each with its row value first. The layer uses
`cell_layer`, the family uses the previous result, and the
background uses the location's exterior equality directly.
The latter applies the same data, plan and options to both
exteriors. `usable_columns` specializes the layer and key
projections to the underlying row of a usable subtype. Its key
is `key a s`, so the projection preserves the actual column
key rather than asserting a fixed key within a row.

These equalities establish the stated row and column fields.
A concrete record equality such as
`recordAt_eq_deep_record` needs a separate argument, as does
any equality of physical replies after changing the column.
Keep the recorded R.13.8.1 premise for both leaves.

The modules print axioms for the audited declarations.
This audit records no VM or axiom result.
