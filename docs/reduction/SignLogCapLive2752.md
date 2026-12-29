# The log lane's scan invariant on the capped signer at 2,752

Covers `SignLogCapLive2752`, `SignLogCapRetry2752` and
`SignLogCapBridge2752`. The cap itself is in
`Uniform2754WorkerThreeLogCap2752.md`.

## Approach

Keep the shape the log lane already uses: `Live n k st s`, with
`n = 2^25 - i` the remaining scan fuel and `k` the free slots. Change
only what the cap changes. The limit register `x26` holds
`bound j = 2^25 - j·2^21` for the stored paid count `j`, in place of
`2^25`. There are 15 slots in place of 26. A new field `open` records
that the current index is below the cap.

The skip, restore and retry steps take the same machine steps as
before. Only the branch at `0x1368` reads the cap. Each step therefore
splits into a continuing case below the cap and a stopping case at the
shared reject `0x136c`.

## Estimate

No step count changes. A skip is 2 steps and a restore is 7. A
continuing paid retry is 37 steps: 4 for the slot test, 4 + 5 + 17
for the resume and its helper, and 7 for the restore. A retry with
all 15 slots spent stops after 3 steps.

## Proof

* `Cap.skip` and `Cap.restore_steps` prove main's two branch facts
  for any limit `L ≤ 2^25` in `x26`. The test compares `i+1` (resp.
  `j`) against `L`.
* `Live.more` and `Live.stop` follow a skip, and `Live.markedNext` and
  `Live.markedStop` follow a history rejection. The paid count is
  outside the scan's writes, so `limitOf` survives every frame
  (`Frame.limitOf`).
* `resume_steps` and `retry_steps` restate worker 8's
  `LogCap.resume_steps`, reading `guardPC i j` as the test
  `i < limitOf s` (`guard_eq`). `ResumeData.live` rebuilds `Live`
  after a continuing retry. It takes the counter and limit from the
  resumed registers and the rest from main's memory requirement.
* The bridge goes both ways. `Cap.Live.scanAt` gives worker 8's
  `LogCap.ScanAt st.1 (2^25-n) (15-k)` from `Live`, given the
  history frame `Both`, the caller's data `Carry` and `15-k ≤ 2^25-n`.
  `LogCap.ScanAt.toLive` gives `Live` from `ScanAt`, given the answer
  tape and the table invariant. Neither invariant holds all of the
  other's data, so the missing parts are explicit arguments.

Both directions hold at the start of the scan. There `i = j = 0`,
`n = 2^25` and `k = 15`, and the tape condition is empty.

## Lean

All three modules are free of `sorry` and of named hypotheses.
Proof note: in `Live.markedNext`, do not reuse the fields of
`Live.more`'s result. Those fields sit at `advance u i`. Unifying that
state with the restored state `tested t …` ran past 14 GB in the
kernel. Each field is rebuilt from a frame onto the restored state.
