# Carry the lower phase guard through heap setup

The lower leaf returns to the port-installation PC. Run the ten
ordinary port instructions on their existing code slice and
transfer their successful fetches back to the installed image.
Then use the checked heap initializer and first descent. Both
already accept a guard exclusion on their fetched instruction
intervals. Their endpoints have the same `Ports` and
`LogHeap.First` records used to initialize the charged search.

The three consecutive source intervals for the ports,
initializer and seek code are [0x4d28, 0x4f2c) plus the seek
slice [0x4f2c, 0x5030) for HT2, [0x41fc, 0x4428) plus
[0x4428, 0x452c) for HT1, and [0x3758, 0x3954) plus
[0x3954, 0x3a58) for HT0. The shared clear helper adds
[0x3be8, 0x3c18). Each source interval excludes 0x1238 and
the next handoff PC for its layer.

Concatenate the ordinary prefixes through these windows.
Preserve zero compressions and the existing ordinary cycle
bound by using the same steps that establish the prefixes.
The initialized environment, saved link and padding follow
from `LogHeap.First` exactly as in the existing setup proof.
