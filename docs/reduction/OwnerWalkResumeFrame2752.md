# Rebase the owner invariant after a resumed offer

Correction to OwnerWalkInitialOffer2752, resume paragraph. Figures measured
by source inspection at 96227071a8 and exact address arithmetic. Paper
argument only. The old fixed-entry frame claim is false.

MenuFrozen.Frozen includes *every* byte below 0x1928, in particular
PAD = 0x18f8. Callback.Away excludes PAD. On the drawn but unscreened
branch with zero status, WalkDebit.pad_resume takes PAD from zero to
one and the retry with count greater than one can continue. Thus the
new Frozen at the old entry would imply zero equals one. This is a
local obstruction to frame transport, without assuming reachability
from the full installed startup.

## Change the induction predicate

Use LivePlus b u = ∃ e, Menu.Table e ∧ (∀ k < 2, MenuMiss.degree e k ≤ 7)
∧ LiveAt z tree q mark fs i j p e b u. At startup take the real entry
from search.tip_inputs. For each existing non-offer edge unpack e,
apply the edge at e (including the two menu premises at the tip),
and weaken the return predicate by reinserting exactly that witness.
For a segment use FixedSegment.bind followed by zero-cost
FixedSegment.next on the injected result. Leave Edge.finish alone,
and retain payment and positivity in Edge.step. Instantiate paid_edge
with LivePlus. Selection and terminal cases are as before.

For a resume from u to t use **t itself** as the new entry. This is
only an index of the data predicate. It does not restart execution or
change the usage accounts. Frozen t t and the new Retained.pos hold
by reflexivity. Returned does not depend on the index. Keep the
same abstract step, list and rootPending cut.

## Read equalities

For each aligned load below use Done.frame from t to u, checking
the aligned address even for a byte projection. Avoid PAD, 0x2008,
[0x4000,0x4060), [0x42000,0x420a8) and [0x100010,0x100070).
Only for entry-dependent data continue from u to e by old Frozen.

* The entry reads 4320, 4376 and 5120 are below 0x1928. Menu bytes
  at 0xffb400+j for j below 1233 or 50 have aligned bases at least
  0x800000. Rewrite each Table clause and the two degree inequalities.
  This also covers the nonce bytes with j = 2k+d, k < 25, d < 2.
* The menu row 0x44000+64(4o+2b+d), o < 64 and b,d < 2, has
  index at most 255. Offsets 0,8,16,32,40,48 stay in the frozen
  half-open menu interval ending at 0x48000. Rewrite Key.active,
  quarterValue, halfValue and hence Key.value and both links.
  For an active cache slot the index below 70 gives address
  0x80000+64(128o+index) with the entire slot below 0x100000.
  Here only t-to-u preservation is needed. Transport ChildInsert
  retention, Key.live, Certified, Points and validity pointwise.
  For nonzero quarter flags first rewrite the nonce and use its old
  bound below 5. This gives CacheOK q t t without freezing cache
  memory at the entry.
* For Store.placed preserve Inventory, Bounds, Modulus and the
  bases and limits by the frame reads. Frame addresses
  0x101000+64j, j < 128, offsets through 40, lie below 0x103000.
  Include Static.modEq at offset 12 and header at 32. Use Slots.move
  with cache retention and the x+16 read for each live Entry
  (0x104000 ≤ x and x+32 ≤ 0x800000). For Heads.move use head_low
  at least 0x103008 for roots 2 and 3 and the aligned x+28 reads.
  Rest.move uses unchanged count and sweep and the nonroot control
  read at +24. RootState uses +16,+24 and restored x6,x7.
* For Held.saved the snapshot restores x4 = 0x101040, so the
  nonzero x4+28 read is preserved at aligned 0x101058. The selected
  pointer is the saved one. No preservation of x8 or x20 follows
  or is needed there. For Held.fromLink start at the live y with
  saved address y+28. Induct on Chain carrying the fact that the
  current link address is a live entry plus 28. Copy its read even
  in nil. In cons use the used-entry fact for the next node from
  the list invariant to renew that bound.

Use the supplied retry and pad bound. Preserve link at 0x100000,
row at 4368 and path at 0x1908. Use Header.callback and Done.table.
For ChildReady use snapshot x27 = 131 and Resume register fields,
with Done.base for x2. The packet at 0x2008 is supplied by Resume.pos,
not frame. Its value is old memory at 0x100008, hence old entry
4320 by posSave and old Retained.pos, hence new entry 4320 by the
first read equality. New control at 0x100008 agrees by frame.

Finally use offer_resume on the same two usage vectors as before.
The reserve rise 38 fits the release 56, with slack 18. This argument
requires no transport of arbitrary guest memory. The changed induction
predicate and the individual rewrites remain to be checked in Lean.
