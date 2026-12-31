# Two answer functions in a physical menu fill

Use ReaderPhysicalPreview at a tip with room. Write q = x.h and g
for the answer function of the right suffix. Assume the same p and
zeros Z as in ReaderPhysicalFitted and equality of projected labels
on the reference support for the two vectors. We require ordinary
rows and cache history on the left only. The right start may come
from another payment. At this point MenuData and Paired hold at the
two starts, and the actual high table is preserved on the left from
its initialized input.

The target for the menu part is Sides.runBorn with each right
execution parameter replaced by g and left Growth unchanged. Add
the following inputs at its call site for owner o.

* History q p a L s and OrdinaryRows x a, using the same a for
  both, and RowZeros (N x) Z of ReaderPhysicalRows. Obtain a
  from Origins.history. Transport the left history to s through
  intervening frames by History.move.
* For each of the two side bytes read at this entry, its bounded
  rank k and support r.present at that rank and the two child
  ranks, with the table nonce equations as in Preview.

The following proof also applies at intermediate starts with the
same rows and an advanced History. In the paired result the two
marks of a slot can differ. Agreement on later reads refers to
control, pointers, roots and bounds, with separate valid marks.

## A common root lemma

For h in {q,g}, take H_h u = h (ringQuery u) and
v_h j = H_h (packets p Z j). The two premises table and actual of
Count.atRankValue are reflexive. In particular we only need
agreement of the specified label outputs, even when these auxiliary
tables disagree. For a supported (o,t,i), take fills f and f'
satisfying AtRank q Z o t i f and AtRank g Z o t i f'. Then

    ∀ e ≤ 7, f.node q e = f'.node g e.

Indeed use d : Fin 8 with value 7−e. Apply atRankValue on both
sides and the given agreement at d under wireLabel. Simplifying
7−(7−e) gives equality of projectTriple at e. Each node is Small
by the second conclusion of Cache.smallWalk on f.start or f'.start,
using smallUnpack for that initial absorb. For a Small triple the
concatenation has value at least hi.toNat * 2^128 and strictly
below 131 * 2^121 < 2^129, so hi.toNat < 2. Apply limbs to the
projection equality, use limbsUnique on the two nodeOf triples
and apply asTriple. This proves equality of all three words.
In particular the root uses **d = 7**. Fill.walk_zero identifies
node at e = 0 with component one of the actual walk for either
capture degree. There is no inference from equality at different
values of e.

## Quarters

For side t < 2 and boolean b put j = b.toNat, sector
T = 2+2*t+j and n = Width.coord k.val b. By the side and child
bounds T is a sector and n is a Rank there. The nonce word is n
by SquareTable.initial and High, on the right by commonNonce.
The quarter slot is (o,t,j,n). Substitution into cell gives site
4*o+2*t+j and nonce n, exactly branchCell o ht k b. In particular
the quotient and remainder of T−2 by 2 are t and j.

For the common header H satisfying Chain.Header p H, let F_b be
quarterFill a H o.val t j n (with the indicated Fin casts).
For c = 4*o+2*t+j < 4*owners p use beforeOwner at 2*c and 2*c+1,
apply asTriple and rewrite both addresses by quarterAddresses.
These are the two loads at a as in Snapshot.ofCopies. RowZeros
at c supplies the bound on the right high word and both projected
operand equations. Apply quarterRank with either answer function.
Unfolding its negative branch gives exactly QuarterAt Z
(branchCell o ht k b) F_b. Hence the common root lemma applies
to F_b on both sides, independently of whether it will be filled.

In QuarterPath.fillBorn keep stage from cache.move and both
Keep.coldStore proofs. Compose hist.copy with copy from l.hold
and use copyMenu at the common height followed by loads to
identify the two loads at u with those of a. heldData followed
by loads identifies the two loads at v with those at u.
Rewrite by the left and right fields of each Arm. Thus the
actual spec inputs on both sides are F_b's arguments. The
header, base and nonce come from the Arm indices. Invoke Chain.run
separately at q and g with the respective ready and dryLink,
and finish each Arm with its own Done. Rewriting spec by these
input equations and applying the common root lemma symmetrically
gives other.1 = pair.1 in Paired.fillAcross. Supply smallSpec
twice and meta l r. This replaces the use of sameSpec and fill.
The two finish proofs retain the link word at the parent. The
left Keep.coldStore and otherSlots still compose by joinCell and
the same left Arm and Done witness Growth.fresh's quarter birth.

Keep the 15 step arm and 243 step chain, plus the 11 step test.
For a hit the test goes straight to the continuation on both
sides by the two flag equivalences at the same membership.
The existing cache moves through the test and Growth.stay gives
the updated history. The price is 11 on a hit and 269 on a miss,
with 267 credit consumed exactly on a miss. This gives the
sharper bound 11 plus the old credit after charging new credit,
hence the published pairedBorn bound of 26.

## Halves

In fillBothBorn take the two beginRun paths at q and g. Use the
two local headers to equate the words by their natural values.
Move the left history by g0.advance where g0 is the Growth.stay
from A.frame and A.cache in that proof. In linkBothBorn run the
two quarter comparisons in order, applying Growth.advance to
the left history after each frame or quarter. Both subsequent
calls see the original nonce equations by frame.nonce_eq and
Hold.mem.nonce_eq. The set only enlarges by the respective
quarter slots, so the half is still cold and both children are
live. The Linked witnesses have the same ordered indices as
above, including when the two nonce numbers coincide.

At the start s,t' of completeBorn use History.quarterStored with
tag and hl, hr. Its first conjunct gives the actual left loads at
the two quarter addresses as F_false.node q 0 and F_true.node q 0.
Use call at q and g respectively, keeping each call's own output.
Move the cache to w,z by the unchanged memories mw,mz. The two
live.root equations identify the right loads with the left ones.
The call's load equations lw,rw',lz,rz and the memory equations
therefore identify both spec operand pairs with these ordered
nodes. By the quarter comparison these are also the respective
F_b.node g 0. This works for a warm child whose birth preceded
the current tip. No right history at q or at g was used.

Form the fill with header H, base parent o t, nonce 0 and these
two ordered operands. For either hash unfold the positive branch
of AtRank as in halfRank. The site follows by physicalHeader and
o*2^15+t*2^14+256 = 256+(2*o+t)*2^14+0*2^26. Use F as the child
family, the two QuarterAt proofs and the operand equations just
obtained. The common root lemma now applies at the supported half
rank. Apply same.fillAcross at w,z to the two Done witnesses
with this root equality and the two smallSpec bounds. The link
metadata proof uses mw,mz at offset 48 followed by linkMeta on
the two Linked witnesses and hl,hr. The left side still supplies
all fields of the half birth, with the two old child cells kept
by Keep.region followed by otherSlots. This proves completeBorn
with the right path at g, still 254 steps.

Compose the three left growth proofs as in fillBothBorn.
The time is 9 + link length + 254 on both sides. The same
consumption of 267 at final insertion leaves the original bound
72 plus old credit after charging new credit. In the warm half
branch the common table byte selects the same slot and flags
select the same bypass. Its stored root is paired already.
Meta relates the child links at the slot and membership of the
targets persists by inclusion. The frame moves preserve these
fields. Neither a quarter request nor a new birth occurs there.

In the two-side composition move History through the spill by
spillCopy and its cache frame, advance it by the first side's
Growth before starting the second, and apply the same rule to
the intervening frames. The high table bytes and the common
arguments survive those frames, hence the supplied rank proofs
are still for the requested cells. The second side may find
slots added by the first. The preceding hit proofs used only
membership and the current relation. Transitivity of Growth and
addition of the two bounds cancel the intermediate credit.

## Dependence on answer bits

Chain.run and call produce complete good paths of fixed lengths
for arbitrary hashes and the stated Done and frame conclusions.
Within these paths there is no need to identify scratch words
instruction by instruction. For every change of unused answer
bits preserving the projected vector, the same calls still
finish, return to the prescribed PCs, and deliver the equal
roots and the separate Small bounds just proved. The subsequent
composition uses only those conclusions, preserved inputs and
the paired live cells. Other slots remain untouched where live,
and cold slots are tested by flag before use. This proves
independence of the decisions and lengths at these boundaries.
A literal assertion that no instruction ever reads a word
containing unused bits would be stronger and is unnecessary.
The public root computation and the owner traversal outside
the two sides remain separate obligations.
