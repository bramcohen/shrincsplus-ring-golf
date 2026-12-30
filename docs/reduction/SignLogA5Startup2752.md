# Isolated startup for A5

Work over the physical boot at 260730754. The statement needed before
the paired owner induction is

```lean
theorem startupBanksOfPaid (x : Paid) : StartupBanks x.v
```

This gives both the top mark bound and the HT0 choice bound. In particular
`ownerBodyBank launch ready (startupBanksOfPaid x).2` supplies the three
conclusions of `ownerBodyGoal` after dropping the additional TopBank on
MISS. No assertion that the startup choices are zero is needed.

1. Carry the caller and bank facts on one seek. Use the construction of
   bounded_signer_caller with exact_run_ranges. At the return from the
   builder its very same joined run gives banks_at_return, using the zero
   interval [0x800000,0x806a50) of the initial signing memory. The entry
   register changes leave that interval alone. AboveRecord and the resume
   postcondition give bank_first. Keep BelowHeap as well for the caller.
   This yields FirstSeek and StartupBanks at one r.
2. Use withinPrefix and loadedReturn on that witness. For the same t and
   n as in topReturn we have n ≤ 4118992405 and StartupBanks t by
   BootEvents.writes and WalkWrites.fromSeek. If x10 vanishes, prefix
   the four entry instructions and use the four-step exit in the proof of missResult. Its negative bootStop
   contradicts the first field of the frame from x.returned.boot.
   Otherwise hitOfRecords applied to the installed batch cells yields
   Chosen at this t. There is no need to identify t with x.tree.
3. From this chosen state, selected_counts gives j ≤ 51860 and preserves
   all addresses at least 0x58000. NarrowRun and Seed.ready preserve
   [0x800000,0xff6000). Keep these equalities in from_counts and
   from_choice, obtaining StartupBanks u at the actual boot stop.
   The combined prefix takes 4+n+1+j+3619 steps, leaving 33 to spare
   within 4416150000. Prefix.finish therefore identifies u with the
   first projection of bothRun. Finally startup_eq_first identifies x.v
   with firstScan u, whose only possible writes lie in [4096,4160).
   Move the banks one last time by first_mem.

This argument compares endpoints only at the common boot stop. Two
arbitrary prefixes reaching PC 0x1010 need not have equal lengths.
