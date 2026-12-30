# Output fields at the initial HT3 parent seek

## Approach

Read the three output pointers from the installed heap using
Loaded.untouched. Retain the last frame and control registers from
the first record snapshot and use the saved return word in Loaded.

## Estimate

The entire allocation of 72 bytes per slot fits below 0x4d7210.
The saved word at 0xb2000 lies between frames ending at 0x9ee00
and lists starting at 0xc0000. No new execution steps are required.

## Math for the proof

For 2 ≤ j < 824 put p = 0x92000 + 64j. The reads at p+48, p+52,
p+56 depend on aligned words p+48 and p+56. Both are in the installed
interval. Their residues modulo 64 exclude the two modified words
at frame 512 offset 0 and frame 256 offset 24. Hence readback applies.
The first two pointers equal start(j)+64 capacity(j), as LIMIT and
OUT each advance 32 bytes per slot. STOP adds four more per slot.
Monotonicity of start gives start(j)+72 capacity(j) = start(j+1)
≤ start(k) for j < k ≤ 824. This proves every truncation exact.

Written consists of port words, two offsets per frame and record
list words. The port and frame ranges end below the saved word and
every record address lies above it. The parent preserves x3, while
Loaded.last gives x28 and Loaded.link gives the contents at x3.

## Lean cost plan

Use the existing endpoint evaluation at 824 and symbolic monotonicity.
Use one aligned address argument parameterized by the three offsets
and two small bit-vector identities. No iteration over frames is needed.
