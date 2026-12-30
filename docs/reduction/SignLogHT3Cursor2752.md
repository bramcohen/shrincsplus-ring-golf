# Saved partner cursors for the HT3 return at 2,752

## Approach

The legacy Ready hypothesis permits an aligned nonzero cursor
before the start of the selected partner array. Allow this once
by reserving one cycle per eight bytes of shortfall. On later
matches, the saved cursor advances and pays for the visited
records. A new row with zero cursor starts at the array itself.

## Estimate

The initial reserve is at most 2,097,152 cycles, using the whole
address range. The clipped end is at most 1,492 records beyond
the partner start because STEP is below 2,984. Each visited
record costs four steps. Thus the scan costs at most 6,000
steps plus the decrease of the reserve.

## Proof

The low bit of STEP determines which child supplies the partner
array. The reserve depends only on that bit, its start word and
the saved cursor. A match at offset i saves the pointer after
i + 1 records. An exhausted scan clears the cursor. Subtract
the new reserve in the two cases and use the clipped end bound.

For a clipped end with a different residue, round the distance
up in units of 32 bytes. Either the endpoint has space for the
extra increment or both pointers have the same residue. In the
latter case the increment cannot pass the endpoint. These are
the two alignment cases of frames three and two respectively.
