# Exhausted root strip to seek

Use the namespace of SignLogA5RootAdvance2752 with Reload
and SignLogA5RootExit2752 at d6e732d35. This handles the last
reload of a strip as well as a strip empty on arrival.

Take g : Hash, a : Place, st : BucketState d c s t [] q,
carry : RootCarry d s t n, rest : Resting d A c s t 1,
draw : Drawn c 1 n and small : n+1 < 2^21. Then obtain

    ∃ u v i j, RootScan g a d c s t u v [] q ∧
      OwnerWalk g a u v i j 4 ∧ Moved d c u v i j ∧
      Resting d A c i j 0 ∧ (field i 24).toNat = n+1

with a left physical prefix from s to i of length at most 18.
Use rootScan exactly as in ReaderPhysicalFocusedBucket2752.
In BucketState.empty generalize the two projections of x to g,a.
The only use in the proof is emptyWalk g a. In particular x13
agrees by the two step fields and st.step, and scan.pc now
selects d.seek+204. Compose scan.walk.physical with the last
walk.physical. No deterministic identification of endpoints of
two bounded prefixes is needed.

Write node for x4 at u equalling 0x101040 by scan.out.left.regs
and st.left.caller.scan.root. Write node' for its right analogue.
Let f,g' be scan.out.off st.left.caller.scan.root and h,k the
first projections of advanced node moved.left and advanced node'
moved.right. The exact input to fill in RootCarry.rest is now
((rest.off f g').off h k), by expansion of Resting.empty.
For the left step rewrite by (advanced node moved.left).2.1
and apply incrementStep with small. Its word is u.getReg .x13,
equal to field s 24 by scan.out.left.regs and st.left.step.
Use carry.step. On the right rewrite by moved.same. Invoke
rootWait twice with draw, the respective frame trans node,
the step just proved, and moved.zero or moved.zero'. Use idle
and fill as in RootCarry.rest. This removes the Paid parameter
from the whole calculation.

## Left seek interface

Keep the fields of ExitLane except replace control by

    i.getReg .x3 = 0x100000
    i.getMem 0x100000 = (rootTree d).link

Use the proof of exitLane with st.left, carry.left, carry.space,
scan.out.left, f, moved.left, moved.pc and moved.inv.left.
Omit the rootTree rewrite and use st.left.caller.link as is.
In particular the proof keeps x26 and supplies Active, x4,
Spacing and the implication on HeadRoom. Apply it to carry.heads.
This asserts no callback station at seek.

Both f and h preserve all memory outside 0x101058. Transfer
OfferAt at 4320 and 4328 and the target at 0x18f0 directly.
Use cursorStable twice for the quiet table and count projections
and hence counts twice for HasCounts. For every still occupied
record use cursorLive twice. Its Entry bounds also preserve
the two label words and links at offsets 16 and 24 because
these addresses lie between 0x104000 and 0x800000 without wrap.
Thus the next supplier can use the same concrete record lists.

## Empty runs in a finite order

Track the list of strips remaining, replacing its head by the
remaining suffix inside a strip. For requested nonempty x::ys
maintain that taking its length from the flattened remainder
gives x::ys. When the head strip is empty, deleting it preserves
this equality and strictly decreases the number of strips.
The list cannot run out since taking from [] gives []. On a
nonempty head the equality identifies its first item by cons
injectivity and gives the invariant for ys after one resume.
This also works when the requested prefix ends mid-strip.
The machine induction still needs a lower seek-to-bucket
supplier for each new strip and initialization of that order.
