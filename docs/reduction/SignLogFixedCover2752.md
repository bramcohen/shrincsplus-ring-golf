# CERT.2.5 is false for the installed image

Paper counterexample with executable trace, for #556. Measurements below
are from scripts/SignLogFixedCover2752.py on main 0b4d812b83 using
tools/rv-run.cpp. PCs and field offsets are hexadecimal where prefixed.
Loop limits and PC meanings are measured by reading the source (also
using the integration proofs at 7eb999adb9). Remaining index counts
are exact arithmetic. No Lean build is claimed.

## One total hash

Use the runner's public fixture, key bytes 00 through 1f, message bytes
20 through 3f, in order. Let g return SHA-256 of the input bytes except
on the following 64-byte inputs. For byte zero equal to zero, high nibble
of byte one equal to 2, and little-endian word at offset 8 in the list

    83 369 108 61 265 300 199 311 45 359 143 81 67 37 315

return 32 zero bytes. Define h from g by one more rule on 64-byte
inputs whose first word is 3. Subtract 0x28c103852021b2b0 from the
word at offset 8 modulo 2^64. For differences 0 through 14 return
the corresponding literal byte string in ROWS in the script, in the
order above. These are functions of the query alone. The actual
counterexample uses h throughout. The auxiliary g calculation identifies
one value of the abstract visit function.

## Measured path

Run `python3 tools/replay_notes.py SignLogFixedCover2752`. The script
checks both literal block digests, instruments HASH and records boundary
PCs without editing any guest instruction. Under h the top return at
0x1010 has nonzero x10. After that the projection to the monitored PCs is

    (11d8 1238 1378 13c0 142c 1454) repeated 15 times, then 136c 1374.

At 0x1238 x25 runs from 0 through 14. At 0x13c0 it is advanced by one
and x12 runs through the displayed list. Each HT2 miss at 0x142c marks
the failed row. At 0x1454 x6 runs from 1 through 15. The load of 15
and unsigned comparison at 0x1458 send the final payment to refusal,
whereas 0x145c returns the earlier ones to the resume helper.
The nonzero HALT takes 646955327 steps and 1981323167 cycles, inside
the limit, hence output none.

Under g there is the same nonzero top return and the same token words
2064 and 72286. All scan indices 0 through 57661 are visited, with
0x1378 only at 57661. There is exactly one payment, x12 = 410 at
0x13c0. None of 0x142c, 0x143c, 0x8cd8, 0x8ce8 occurs. Successful HALT
at 0x74bc takes 547853695 steps and 1104091702 cycles.

## Why this gives a fixed-loop success under h

* BootProof.outerMiss (SignLogS11Miss2752) would require a return at
  0x1010 with zero x10 on a missing root. The monitored return is unique.
  Thus the root exists. The top scan uses common queries, and the seed
  is outside the changed tag-3 inputs. In particular both runs share the
  mark and start. The low start word is the subtraction constant above,
  also obtained by subtracting the scan index from the salt at payment.
* Apply the scan decode in SignLogCapScan2752 (route, coordinates,
  history) along the actual scan paths. The gate proceeds to 0x1378 on
  a pick, before the history tests. The column at payment is the last
  place coordinate. Thus the first 15 h replies pick distinct columns.
  Under g no index before 57661 picks and that index picks column 410.
  The h and g scan answers agree from 15 through 57661 since the offsets
  do not wrap back into the overridden range.
* To identify the g visit, use the **construction** of selected in
  SignLogA5Selected2752. At the first payment physicalLaunchGoal gives
  actual Steps from the paid state to w. launchVisit gives Reached and
  Agreement. Started.visit_eq and Stages.compose_eval identify the visit
  with the program outcome. Any failed stage would force, by reached_end,
  the corresponding failurePC at runPrefix. Each component of runPrefix
  runs the same deterministic image from w to a stop (SignLogIssue2752,
  SignLogRetryChain2752). No failurePC occurs before the successful halt.
  Thus the visit returns success. An abstract ExitLink alone would be
  insufficient to identify a PC on this path.
* The same visit succeeds under h at that salt, answer and place.
  SignLogTarget2752 stage3, stage2, stage1 and stage0 constrain every
  stage query to permitted, whose first conjunct excludes word 3.
  Apply query agreement successively in compose. This includes the
  restricted startup inside segment. No history is an argument to visit.
* In the fixed loop, any earlier success suffices. Otherwise, every
  earlier payment adds only a record in its own column by addrEq,
  regardless of failing stage. No earlier record can exclude 410.
  At most 15 slots have been spent, leaving at least 11 of 26, and
  57661 < 2^25. Hence the fixed loop succeeds and gaveUp is false.

This contradicts ActualCover in SignLogMarkTail2752 for h. The capped
route in SignLogS11Complete2752 uses cap_tail_le with installedActualCover
from SignLogA5Actual2752. It requires gaveUpCap, whose stop at 15 agrees
with this trace. Keep that route through installedCompleteOfPhysicalOwners
and remove the old fixed-loop premise from the checklist dependency path.
