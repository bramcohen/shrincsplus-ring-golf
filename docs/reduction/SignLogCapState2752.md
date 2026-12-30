# Capped scan state at 2,752

## Approach

Index the physical scan by the absolute index i and the paid count j.
Retain the ordered history and both lookup structures. The payment
witness contains the original scan state, the selected place and the
physical state at 0x13c0. No semantic tape is needed for termination.

## Estimate

The saved message, seeds, marks, coordinate tables, top path and
history all lie outside the interval [4096,4192) occupied by the
working header and answer. The full paid count is at 0x18d8.
The saved scan counter can lag the live index.

## Proof

The header, seed registers, x25 and x26 establish the salt and guard
conditions. Use the target registers and the persistent memory
separately so a failure can restore registers after the tree has
clobbered them. The retry words cover the saved message, high tables
and both marks. Add the low seeds, the saved path addresses and the packer
words from SignLogCapPads2752.md. The six root words preserve both
the marks and the quotient equations. Each pad stays zero.
The bitmap and log require a separate frame, since a failure updates
one of them. The history length equals j throughout each scan.

## Count-table invariant

Every active state carries allCounts on its bitmap memory.
The protected count cells lie between 0x10000 and 0x40000.
They avoid the scan header and the failure writes. Carry can
move either through equality of all these cells or through a
fresh proof of allCounts and equality of the other retained words.
