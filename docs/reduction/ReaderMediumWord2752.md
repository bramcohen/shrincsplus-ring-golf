# Reusing the high terminal word at q = 50

Let H be P2.z11 in Uniform2754PairedHighTerminal, and M the recovered
MediumRun.z11. Both use a 624-bit row of three 208-bit slots. Exact
integer comparison gives M >> 2496 = H >> 16848. Indeed, shifting H
down by 23 rows leaves differences only at slots 1, 2, 4, 5, 7, 8,
10 and 11. The remaining rows therefore agree after dropping four
more rows on each side. Write R = M mod 2^2496 (619 hex digits).
Quotient and remainder give M = ((H >> 16848) << 2496) + R.

Use the expression directly for P2Kernel.M.z11. It takes two shifts
and an addition on at most 46,176 bits, negligible compared with module
loading. No estimate for the twelve later broad words is inferred.
MediumBoundary.terminalHit remains the kernel check at all 153 slots.
For Direct, P2Kernel.z11 and z10 reduce by rfl to P2.z11 and z10.
The SHA256 values of the bare ASCII hex digits matching the original
Kernel are respectively
`2b9110bb4cc9194041875630641554934e8c6622f6d1ee8fdadaca2e23430d0d`
and `b10490b336ebded0b0103f8fb201e50c4bca0f97be4ac131248bafb5b975ea30`.
