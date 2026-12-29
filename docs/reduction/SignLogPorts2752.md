# Offer counters after the lower leaf calls

## Approach

Use the log image for the ten setup words after each leaf return.
The HT0 load uses a negative 12-bit offset. Check the assembled value
against the enlarged row allowance. Retain the separate step count and
query trace at the start of the heap installation.

## Estimate

HT0 loads 1,100,000, HT1 loads 1,090,041 and HT2 loads 1,328,199.
Setup takes ten ordinary instructions and asks no queries. The control
index moves to 0x2008 and the low half of 0xb2010 receives the offer
counter. Neither store aliases the scan frame.

## Proof

Use a straight-line check on the decoded words to establish that the PC
advances by four until the end of setup. Every intermediate PC lies in
the interval from 0x3000 through 0x5fff, which excludes all layer stops.
The symbolic execution determines the registers and memory. At HT1 and
HT2 reuse the installed results. At HT0 decode the changed immediate.
