# The closing premise of the concrete signer tail

The closing argument in [SignLogCapClosing2752.md](SignLogCapClosing2752.md)
supplies `hclosing` in `SignLogCapMomentTail2752.tail_concrete`. The tail
proof already obtains the actual evaluated state at the rejection PC and
requires the count to stay constant for every later fuel. The argument
below supplies that equality for any sample.

Fix a sample `x` and fuel `t`. Suppose the evaluated run at `t` is
unfinished and its state has PC 0x136c. For any `n ≥ t` write `n = t + d`.
The evaluated split theorem gives the compression count at `n` as the
count at `t` plus the count of the residual execution with fuel `d`
from that state. This split carries the same image and hash function into
the residual execution.

The installed exit window gives `LogCap.reject installed.exit` at this
state and hash. Its postcondition is constantly false and its compression
allowance is zero. Applying `FixedSegment.sound` with fuel `d` bounds the
residual count by zero, hence it equals zero. This includes `d = 0`.
For a separately supplied stopped prefix,
`split_compressions_terminal` already gives equality without a PC premise.

The exact adapter to `hclosing` takes the initial-event predicate, the
fuel-limit hypothesis and the disjunction of inactive cut counts as in
`tail_concrete`. Its proof uses the unfinished-prefix and PC hypotheses
as above. The tail proof still establishes those hypotheses at the
selected stage endpoint and uses its existing cut-order argument for
`n ≥ t`. No extra assumptions about cut search or the paid transition
are needed.
