# Initial resume on the capped signer

Starting at 0x11cc, four instructions load the saved seed and scan
index and call the five-instruction limit helper at 0x3bd4. The
suffix at 0x11dc uses seventeen instructions, the restore at 0x1220
uses six, and the guard at 0x1368 uses one. The initial index and
paid count are both zero, so the guard reaches 0x1238. This is
33 ordinary instructions, with no calls to the hash oracle.

`LogCap.boot_steps` uses the installed windows directly.
`LogCap.boot_ready` gives the initial ready state from the empty
history and the data retained by the caller. `LogCap.boot_cut`
combines these two conclusions for a fixed hash.

For the stopped interpreter, `LogCap.scan_suffix` uses a separate
slice for each of the five parts. None contains 0x1238. Thus the
exact step count applies before the first scan stop, and the trace
is empty. `startup_first` compares two stop predicates, assuming
the first of the two stops is 0x11cc and the remaining fuel suffices.
`boot_front` carries the same initial data through this comparison.

Run `scripts/SignLogCapBoot2752.py` for the initial case and the
two sides of the guard for each paid count below fifteen.
