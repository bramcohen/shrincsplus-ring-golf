# Tip append after the common menu reply

Use the three OwnerMenu.Entry sites. Assume x7=0 in both lanes,
equal initial x26, the same f, a, n and arguments, and the menu
hypotheses of Sides.run. For each j<n with b=a+32j, retain equality
of the full two payload words, the two 32-bit child reads, label
and current twin flag. The children name common live half slots.
There is no equality assumption at END.

## Scan and transfer

Let z be the common reply and write lo,hi for its reduced limbs.
OwnerMenu.Back.lookup_eq moves the lookup back to entry memory.
The two plans agree by induction on n. Zero gives cost one, no
match. At a successor the low comparison agrees, hence so does
probeCost. The high comparison also agrees. Equality gives cost
nine and the same first address. Otherwise recurse from a+32
using j+1 and add the common probe cost plus two. A successful
address i lies in [a,a+32n) with (i-a)%32=0 by search_found.

Use the actual 25-word block at each site on the log image. The
block contains a backward edge and dispatches out of the block.
Apply the instruction proofs of OwnerTipCode, OwnerTipScan and
OwnerTip at an arbitrary image with CodeAt for these words. Their
single-step rule uses only CodeAt.fetch_at, decoding and ordinary
execution. The three initialization instructions label and clear
the new record without touching a preceding payload. For n=0 the
test goes to word 21. Otherwise compare low then, on low equality,
high. A hit sets x26 and both flags and jumps to word 21. A miss
advances by 32 and jumps to word 10, giving exactly the induction
above. At 21 update END and branch to resume since x7=0. This
proves Done on the new image with cost at most 7n+9. Resume lies
outside the owner exit windows at each site. Thus this is a dry
extension to each good trace, with equal lengths. Including the
menu the charge is at most 264+7n plus the decrease in cache
credit. Charge 7n to the change in n(n-1)/2 times seven.

## Extending the occupied prefix

Recover OwnerMenu.Result from Back and Done by the argument of
OwnerMenu.result. All three possibly written aligned words (f,
a+32n+24 and a matched i+24) are above the cache. Hence the entire
post-menu cache survives. For every earlier b, Back preserves all
four words. Done.frame preserves the payload and packed children
even when b is the match, by alignment modulo 32. Use Done.words
at b+24 to preserve its label, including the matched case where
the high half of that word changes. At b+28 use Done.matched for
a match, and Done.words otherwise. Both lanes therefore read the
same flag. Old live children persist by inclusion.

For the appended record use Result.root, Result.left, Result.right,
Result.label and Result.twin. The low and high words agree by the
common reply. Each link is the corresponding live address truncated
to 32 bits in both lanes, by Sides.run. The label uses the same
low byte and the flag uses the same plan. Result.last is a+32(n+1).
The resulting x26 is one on a match and otherwise its common old
value. This supplies the induction step at an owner tip, independent
of data in the next free record. Keep Result and the live witnesses
for the parent. Indexed root children use a separate link at +28
and do not use this tip flag argument.
