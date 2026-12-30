# Transporting an indexed root scan in the paired owner proof

Start at the two physical call sites with AtScan, PairedInventory,
the same chain list and terminal link, and every listed record occupied
on the first side. Keep Held from the original seeks. Use both_scans
directly so each full Steps witness remains available. The resulting
PC is seek+204 on the empty list and seek+176 otherwise, the same on
both sides. For each height neither endpoint lies in the owner exit
windows. OwnerExit.stopped therefore gives the stopped prefixes and
drySteps gives empty query traces, at most 14 steps each. This argument
does not infer the trace from a cost bound.

Scanned.off limits the changes on both sides to the dword 0x101058.
For general reuse take the protected words to be

    [0,0x18f8), [0x1900,0x1928), [0x10000,0x40000),
    [0x48000,0x80000), [0x800000,2^64).

Those include the owner inputs, every count cell, high memory and
every address of the physical retry frame by the same cases as
offerFrame.lower. Also fix the pad at 0x18f8, saved position at
0x100008 and the dword at 0x100010 (the count is its low half).
All are disjoint from the cursor. This yields OwnerQuiet on both sides,
the physical LowerFrame and retention of all high records. Thus Held
and both credits transfer. Given pairBudget at the endpoints with
residual allowances L and R plus their credits, prepend the two dry
runs using L+14 and R+14 plus the original credits.

For the successor use off_frames. An occupied physical address remains
occupied since its frame start is unchanged by OffCursor.start and
the index bound is unchanged. For a nonempty list w::ws apply
scan_suffix on both sides, using Entry from the original inventory
for every listed address. The new selected links equal w+28, the
chains start there with suffix ws, x16 equals w+32 on both sides,
and the consumed record and every member of ws remain occupied.
This is the input for the subsequent root match. In the empty case
Scanned.empty gives full memory preservation and no partner is read.
