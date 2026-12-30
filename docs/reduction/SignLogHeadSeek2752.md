# First seek on the capped image

`LogHeap.Seek.installed` covers all 65 words at each lower seek entry.
The replacement at index 38 calls the shared partner scan. The
`Window.segment` interface requires equality of the exact sublist it
executes for every layer. This lets the tests at 0 through 5 and the
join at 6 through 17 reuse the symbolic calculations of `TopSeekCode`
and `TopSeekDispatch`. The room test is specialized for each of the
two full destinations.

`SignLogPortFields2752` handles the ten port instructions.
After [installation](SignLogHeadInstall2752.md), `Ready` tracks both
the frame fields and array clears. Its preservation statement covers
addresses below the frames, the gap up to 0xc0000 and addresses from
0x300000 upward. The exact memory description remains available
through `Indexed`.

`LogHeap.first_run` descends with zero STEP and CUR, so each join
selects the left child. The root needs 13 instructions, intermediate
frames need 18 each and the first tip needs six. The endpoint specifies
the empty frame, header, triple pointer and the nine doublewords at
the start of the leaf records. The initial path never executes index
38. Run `scripts/SignLogHeadSeek2752.py` for an independent replay
using positive room and the leftmost spine.
