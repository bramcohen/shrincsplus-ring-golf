# Preserving HT0 choices through the owner installation

## Interface and estimate

Use the HT0 projection of StartupBanks from
`bramcohen/w2-bank-proof`, SignLogBootBanks2752.lean. At launch state
v the projection supplies Choices v by LowerBank.choices in
SignLogScanBanks2752.lean applied to each chain and digit. The proof
below only consumes this projection. If supplied at the end of
bothRun, transport it by first_mem and startup_eq_first, then
Started.launch_eq, with the same boot evidence as in
SignLogCapChildLaunch2752.md.

Preservation should hold on every address at or above 0x800000.
There is a gap of 512 bytes between this threshold and the high
part of Beyond. The coarse estimate allows a head array to start
at the threshold. The actual arrays start at the limits of frames
2 and 3 and each fits strictly below the threshold on its last
doubleword address.

## Frame proof

For each j below 21 and d below 54 the record starts at
0x800000 + 24(54j+d). Its three lanes add 0, 8 and 16 and all
fit in a word. Thus a frame above 0x800000 transfers Choices.
Payment, decoding and target installation preserve this range
by decode_above and install_above. For the ring run retain the
frame during to_clear. Metadata preserves these words, Safe
includes them, and Row2.Output.other applies by the written
bounds with 8 times 2 to the height at most 512. Menu selection
preserves them by OutsideMenu. The dispatch before entry only
writes the low pad at 0x18f8.

For entry to seek use the same decomposition and determinism as
the debit readback in SignLogCapChildEntry2752.md. The prologue
writes only 0x2008 and three control words starting at 0x100000.
The row loop leaves the high range alone. Its final state w has
the same frame words as the seek t by the coarse clear bound on
low addresses. In particular its two head pointers equal those
in t. By Ready.firstLimit they are the limits of the corresponding
child layout, both with capacity 12250. For either index i the
address of clear store j is

    base(i) + 32 * 12250 + 8j,    0 ≤ j < 64.

By limit_room the same expression with 512 in place of 8j is
at most 0x800000. Thus Cleared.other applies on the entire high
range. This argument requires the actual execution through the
installer, since the coarser frame in Ready alone omits the gap.

Retain the pre-entry memory equality and the exact installation
from a single dispatch. Use the private selection and row arguments
of SignLogOwnerDispatchTree2752 and SignLogOwnerTreeStart2752
locally to preserve these witnesses together. Concatenate the same
charges as in SignLogCapChildNormalized2752.md and transfer Choices
to this seek before applying normalizedPrepared.
