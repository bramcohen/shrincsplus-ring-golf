# RS-04a compact late-bound dependencies

## Approach

Keep the three existing summands of the late proof. Prove the final
rational comparison in LatePort and remove its import of the unrelated
local M1 bounds. Shrink the terminal coefficient cache used by the
same incomplete-row proof. The existing `fastH_eq` kernel checks
still compare the cached coefficients with `H`.

## Estimate

Measured using the pinned header parser on `941a44709649b44c663186b33605a93cfbfce29d`:
the LatePort edge of the certificate contributes 967 exclusive
source modules and 9,679,971 raw bytes. Deleting that edge would also
delete the required proof. Deleting only the M1 edge from LatePort
removes 1,084 modules and 6,864,585 bytes from the standalone LatePort
closure, while the certificate keeps all these imports through other
routes.

Measured by decoding the previous 232 coefficient rows from the
bundle, 4,725 of 6,728 fixed-width fields are zero and the widest
coefficient is 515 bits. The previous row literals represent 134,827
bytes when each integer is rounded up to a byte boundary. The
variable-width payload and its offset fields are estimated at
85,837 bytes assuming full 30-entry offset vectors for nonzero rows.
Packed venue bytes also depend on formatting and the packer.

## Worked argument

For each row and each k from 0 through 28, store the integer
coefficient in its shortest binary form. Pack the concatenation in
little-endian order and record all 30 start and end offsets, including
zero and the final extent. Each offset fits in 14 bits, since
29 times 544 is 15,776. A zero coefficient gives two equal offsets.
For the k-th coefficient, shift the payload by its start offset and
take the remainder modulo two to the power of its width. Lower bits
are discarded and higher fields are multiples of that modulus. The
original fixed-width row can be reconstructed by placing each
decoded coefficient back at bit 544 times k.

An absent row uses zero payload and offsets. An index k at least 29
returns zero, which agrees with the previous rows of width at most
29 times 544. The `fastH` load index remains unused. The proof of
the late bound and its buy-in terms use the same statement types and
the same exact coefficient values.


## Replay

Run `python3 -IB generators/Uniform2754LateProductEndData.py` from
the repository root. Measured after regeneration, the modified Lean
source is 175,898 bytes versus 271,906 bytes in the prior bundle,
a reduction of 96,008 raw bytes. An independent Python reconstruction
compared all 232 rows and 6,728 coefficients, including zero padding,
with that prior source. The kernel smoke check compared the old and
new digit readers for both cases, all flags, k from 0 through 30, and
e from 0 through 29. It also checked the default case with c = 2.
