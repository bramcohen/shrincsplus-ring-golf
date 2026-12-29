# Output-only signer stages for 2,752

For the output-none event, the next search needs a natural number
target and the final output needs only the fact of issue. Use the
[recorded oracle computation](SignAddressStages2752.md) with
[the machine's path exits](../../src/SignLowerPick.lean). This keeps
the actual non-power-of-two moduli and the actual tip schedule.

From a fixed scan template construct the paid state at 0x13c0 and
use the deterministic decoder. At HT2 include the top path. At HT1
and HT0 install the incoming target at 0x18f0 and the appropriate
cursor at 0x1908. Start just after the preceding reveal. The tree
identifiers are the upper coordinates with the lower coordinates
zeroed. For each tree stop at the path exit, miss handler or reject.
At the three path exits 0x1d68, 0x1f0c and 0x2054,
[Lower.Output.target](../../src/SignLowerPath.lean) gives respectively
the residues modulo 55713, 55563 and 54398.

Record the answers on the run with marked leaf zero. Take the flag and
compression count from that run. Evaluate the selected leaf on the
recorded answers for the target. Query containment suffices for this
last equality and introduces no additional calls. The lower path and
reveal have no HASH. Start the owner at 0x20ac with the actual
coordinates, salt, digest and target, and report a value on successful
halt. This projection makes no claim about the wire bytes.

The stage equations are exact conditional on agreement of the normalized
and live runs, coverage of the selected leaf's queries and valid exits.
In particular rejection or exhaustion is not an ordinary retry. The
bounds for the physical cuts and certification of the image search and
owner continuations are independent obligations.
