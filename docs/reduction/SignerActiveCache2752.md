# Active owners in the counted walk

The cache argument in SignerFreshArrays2752 requires validity for
every key that can be read. The address budget in SignerCacheBudget2752
may still count all 8192 flag slots. They serve different purposes.

## Which owners have a validity invariant

The clear_menus loop in generators/sign_image_2752.py at 9b5586cc3
starts at 0x80000 and ends at 0x80000 + 8192·w, with w the current
owner count. It stores zero at offset 56 and advances by 64 bytes.
SignStoreOwnerClear.clear_to_seek gives the flag equation for
j < 128·w. At w = 16 or 32 this leaves flags for higher owner
numbers unconstrained. For example, slot 128·w is the first
quarter slot of an inactive owner. A pre-clear memory with that
flag set and its saved nonce incorrect still has those two words
after the clear. An implication from the range of cleared words
alone to a globally valid cache would therefore fail.

Use the active definition introduced in fc4126a62 on w8-child-insert
and present at 7861ba0a8 on astra-w17-owner-rows. The following
file names use the SignLogCap prefix and 2752 suffix. At entry e
require, for every key k,

    k.owner < 2^(e.getMem 4376).toNat  and  k.live s
    imply k.valid q e s.

MenuKey.Key.number is 128·o + 5(2b+e') + n for a quarter and
128·o + 20 + 25b + k for a half. The within-owner parts are
respectively in [0,20) and [20,70). Mixed-radix division recovers
the fields. MenuKey.Key.unique and addr_nat give distinct aligned
addresses. MenuScope.Key.flagSlot puts the flag of every active key
within the clear. Apply cacheAtSeek with the depth word from
ChildInstalledStart.startRunning. In particular this argument
starts anew on a retry of smaller width.

## Keeping the invariant

MenuKeep.CacheOK.keep requires both Retained and that a live key
at the new state was already live. The second premise follows from
unchanged flags for MenuSilent.Silent.cache. For a cold fill apply
MenuKeep.CacheOK.fill directly. At the new address use Key.unique,
the computed root and mark, the nonzero flag and preserved links.
At any other address the flag was unchanged and the old live entry
is retained. For a half the linked condition includes the two live
quarter flags. Both quarters have the same owner as the half.
MenuRekey.transport uses agreement at 4376 as well as the frozen
value and link fields when changing the reference state.

At a leaf frame j, the heap bounds give w ≤ j < 2w. Its owner
operand is the word at frame offset 40. The leaf layout gives
j−w there, below w ≤ 64. The entry depth word encodes the height,
so j−w is active. This is the act proof in ChildFramesTip.Frames.tip.
Both half indices and all their quarter calls keep that owner.
Use MenuHalf.halfPrefix to obtain the loaded quarter values from
the two active live witnesses. MenuComplete.menuPrefix carries
the result through the physical tip. The hypotheses for ordinary
execution here are distinct from requiring a successful reference
list when proving a selected prefix.

## Combining the two source snapshots

At df3dfa691 the counted walk has an earlier MenuKey with a
global CacheOK. Merely taking that walk and replacing MenuKey
by the later definition leaves a missing argument. In particular
WalkHalf.halfPrice at line 39 applies cache to key and live.
Under the active definition its application also needs act.
Use the following proof path for the counted variant.

1. Keep entry.getMem 4376 = h.value from searchDepth as part of
   the installed walk state. In WalkLeafSave.Store.leaf use the
   same placed.cells and leaf equation as in WalkLeaf.physicalEntry,
   together with that depth equality. The arithmetic is the proof
   in ChildFramesTip.Frames.tip, independent of xs and its contents.
2. Pass the resulting owner bound to WalkTwin.Slots.tip,
   WalkTip.menuPrice and WalkFront.frontPrice. The equality arg
   after OwnerTip.prepare rewrites it for Cached.args t.
3. Thread the same bound through WalkMenu.runPrice,
   WalkLinks.linkedPrice, both calls to WalkAdvance.advancePrice,
   WalkFill.fillPrice and WalkHalf.halfPrice. For the quarter key
   in loaded the active premise reduces to the supplied owner
   bound. The existing CacheOK.fill conclusion and Silent.cache
   still suffice, since neither changed its argument list.
4. Keep the address-based Retained charge across each of these
   steps. No extra machine call, flag initialization or capacity
   increase is involved. A stale inactive slot cannot be requested
   on this visit. On a later wider visit that slot is cleared first.

This is a paper compatibility check. The counted path at df3dfa691
and the active path at 7861ba0a8 have separate Lean statements.
The latter already provides the active invariant for the unpriced
walk. No joint build or checked transport of the counted lemmas is
claimed.
