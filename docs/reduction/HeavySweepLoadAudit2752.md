# Independent audit of the heavy retained sweep and load tables

RA-24 at pinned revision `959493032a`. The checklist's two
module pointers do not occur at that source tree. The corresponding
claims and actual declarations are below.

## H.1.ASM — SOUND

`Short2755.Primary.RootGame.Alias29.Reentry.LargePort.heavyInputs_closed`
is in `Uniform2752HeavyInputs2752`. It supplies the closed
`HeavyInputs` record. The sweep claim is its `.sweepRetained`
projection. In particular there is no standalone declaration named
`Uniform2752SweepBridge.heavy_sweepRetained` at the pinned tree.

The field in `Uniform2752FinalAssembly2752.HeavyInputs` takes a live
index in `range 98` at load at least 46. It bounds the weighted sum
of the sweep charge and the regular allowed-event mass by the
sweep ticks. `sweepRetained_of_caps` is stated at that exact type.
The upper cutoff comes from `live`, and the allowed interval
selects the two directed check outputs from `sweep_directed_all`.
The donor cap at the same width and load is passed with them to
`sweep_of_directed_check`. The closed record fills the cap with
`SweepDonor.sweepCapAll_closed` and installs the three other
retained/date suppliers in the same record. `heavyInputs_closed`
and the sweep suppliers have axiom prints. The audit covers the
sweep field's composition with those named suppliers.

## H.2.1 — SOUND as a checked-table adapter

The actual declaration is
`Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Fast.CheckLoadFast.tables_of_load`
in `Uniform2752S1bCheckFast`. It takes the wave validity, cyclic
book, complete-word predicate, deterministic cap equality, four
Boolean checker facts and the endpoint equality. It produces
`(D k).Tables k q z u d (early k) (middle k)` for the **same**
cell data and width. The conditional adapter's checklist pointer
should use the actual module and qualified declaration.

The selection, transport and concrete checks fill the corresponding
fields using the common eight endpoints. The front proof first
uses the dispatch check to identify a valid slot. In the false
branch, the slot lookup, rate, min bound and front table match the
row certified by the factored front check. In the true branch,
support implies the lower bound on the date required to activate
the separate seven-index check. This avoids relying on the default
slot when a dispatch would be out of range. The remaining early
and middle budget and cap fields come from the concrete check.

`Uniform2752S1bAll` imports the 17 load slabs numbered 29 through
45, each with `k : Fin 3`, for the stated 51 cells. The inspected
load 29 slab supplies the adapter's four load checks by
`decide +kernel` and applies its `tables_all` to the first and
middle price lemmas. Its separate data file uses the existing
`eval%` constructors and stream decoder to form data, which the
checks then consume. The adapter and final aggregate declarations
have axiom prints. This source audit does not certify the run time
of the 17 checks or replace their VM verification.
