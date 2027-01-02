# One synthetic state for the two owner-start predicates

This note transcribes the joint-start construction of ReaderOwnerExit2752
in PR #679. It is the owner-carrier input to the R.13.2.2 winner test.

## Boot and dispatch evidence

Construct a counted fixed boot with the statement

    ∀ input, ∃ v, FixedBoot input v ∧ LogCap.HasCounts v.

Run Counts.run exactly as fixedBoot at PC 4332, using initialZero
on [0x10000, 0x40000). Its Done.pc gives the entry to Narrow.run
at PC 4372. At the output v, allCounts.from_rows takes those two
Done records and a reflexive memory frame. The width-54 table
for FixedBoot follows from row.tables using the two counted DP
witnesses, then HalfDecode.from_counts. An address at least
0x40000 is at least 163440, so Narrow.Done.frame followed by the
Counts.Done.frame preserves the original high memory.

Refine seekInstalled by keeping FreshCounters and the installed
join headers for its own result. Use the dispatchInstalled call
already present in that proof. The full run from its selection
state has length and charge height.total + 390. With that run
and the selection state's PC, stack and depth fields,
Counters.dispatchFacts gives the count and headers. Obtain the
zero pad from Counters.dispatchPad on the same Dispatched
record. Project out these extra conclusions for existing callers
of seekInstalled.

Likewise refine Synthetic.seek with the counters, headers and
the zero label words on [0x44000, 0x48000). Apply KeptCopy.labels
on the same dispatch, then wipeZero for the state wipe x, to
obtain the latter field. The existing InstalledCut and
SearchStart are still supplied by that same dispatch.
