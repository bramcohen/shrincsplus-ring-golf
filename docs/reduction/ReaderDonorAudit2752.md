# Regenerate the W23.DR payload from prices

Use python3 -I -B tools/replay_notes.py ReaderDonorAudit2752.
ReaderDonorAudit2752.py checks the source order in
Uniform2752RetainedDonor at 1b6c24256. It follows the
RetainedDonor2752 generator for the selection price calls,
and SizeRoutes2752 at 3440127ea for the byte encoding.

In each of nine endpoint functions check that j runs from
zero to 35. In source order visit true first and false second.
The true branches for j below four supply 36 zero words over
the nine functions. For the remaining 612 words use the
ten separate field values for each of 36 dates from dated.
Encode differences against the previous date in the same
field, then decode with an independent ten-position history.
Compare the 360 decoded fields against the price inputs and
their combined integer against the corresponding literal.
This checks all 648 words. The payload depends only on
the price inputs.

The original literals have 1431306 B. The encoded payloads
total 519710 B with maximum length 1230. Their SHA-256
including LF in source order is
c50b4aaa3c87a7468251f183666e4e62fcccf577c00ace4cd616fe6150018b54.
This checks the existing row W23.DR and makes no pricing or
Lean claim.
