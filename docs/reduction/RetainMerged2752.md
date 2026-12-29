# One grouped expansion per block at 2,752

Expand the ordinary and fresh sources to sparse columns, append them
and render all columns together. Keep the ordinary list calculation as
a fallback for an input whose four window counts exceed q. In this
way the comparison holds on every source list, independently of any
proof that only feasible windows occur.

On feasible ordinary states the refined incoming digit estimate gives
at most 2^590. For a fresh source the y loop guarantees y at most q,
so q-k-x-y+y is at most q. Its slot width is at most 198+14q, hence
at most 590 when q is at most 28. Reading a slot takes a remainder
and gives the required bound even for an arbitrary full word.

By the [column](RetainColumns2752.md) and [rendering](RetainRender2752.md)
identities the unrounded output value is the sum of ordinary and fresh
prices. This is the reference expansion on each input. The target
sweep still rounds only after merging. The earlier q=6,9,12 row
counts apply to this ordering. The local equality also suffices for
the forward bound if a later rounding left duplicate targets.
