# Bounds on the selected lower records

Target the interface at 31ebad193d in SignLogLowerReturnResult2752,
in the namespace SignerLog.Scan.TargetStages.Retry.A5.

```lean
theorem recordBounds (p : Place) (l : Layer) : RecordBounds p l
```

Use Produced and Won at the same heap. The flag limits on Inputs can
remain unused. They concern the origin of the queries. The arithmetic
below holds for every 256-bit answer. The caller supplies the marks
part of sourceBounds separately via incomingBank.marks, since those
words come from the incoming bank. The selected trail alone restricts
addresses but leaves label limbs unconstrained. For example, two
all-one limbs have value 2^128 − 1, above 131 times 2^120.

## One predicate on occupied records

Write C for LowerFrames.count l and b for HeadTrail.width (wireIndex l).
The tip threshold C/2, width b and nonce radix R are respectively
(512,120,8), (992,119,3), (512,119,8) on HT0, HT1 and HT2.
Let V(r) = r.lo.toNat + r.hi.toNat * 2^64. Require at every frame
j with 2 ≤ j < C, for every member r of its record list,

```lean
V r < 131 * 2^120 ∧
  (C / 2 ≤ j → r.left.toNat < R ∧ V r < 131 * 2^b)
```

The deep bound applies to both members of the bottom pair, even
when the route at HT1 is short. No tag or link is constrained.

For either reduction let d be the middle-limb width. It is 56 for
pairRec, and 56, 55, 55 for tipRec in layer order. The upper word is
(D shifted left by d) OR M, with D the third 64-bit limb modulo 131
and M the middle limb shifted left then right by 64 − d. Thus
D < 131 and M < 2^d by bv_shl_shr_toNat. Since 131 times 2^56
is below 2^64, the shift does not wrap. The fields are disjoint,
so nat_lor_eq_add_of_shift gives M + D * 2^d < 131 * 2^d.
The unrestricted low limb adds at most 2^64 − 1. This proves
V < 131 * 2^(64+d), and 64+d = b on tips. For a tip the left
field is the truncated length **before** insertion. TipAt.room and
the final arm of schedule give length < R, so both truncations
preserve this natural number.

## Induction on Produced

The empty heap has no records. At a step inspect Live.1.1 exactly
as in Traverse.links_step. The proof may use any hash h at each step.
Seek, row advance, cursor installation, pop and resume either leave
the frame array alone or use restate_recs. The stopped case is
excluded. In the tip case obtain TipAt.of_case from the live physical
state. The preceding calculation proves the new record satisfies the
predicate. In the matched phase, MatchAt.join places the active frame
strictly below C/2. Hence the universal pair bound suffices in both
the match and append arms. The no-insertion arm leaves the list intact.

In each insertion, frames other than the active one are unchanged by
Function.update. Split the active list at the appended singleton.
An earlier record may be replaced by flagged or linked. Both operations
preserve lo, hi and left definitionally. When the replacement index is
in bounds use List.mem_or_eq_of_mem_set and List.getD_eq_getElem.
When it is outside, List.set_eq_of_length_le reduces the list to the
old one. This avoids ever assigning the invariant to a default record.

## Read the actual pair

Take s, hit, view from Won.view. Set pairs = pairsOf l p s.
Use trail_pairs with hit and Won.links. Move this very trail to t by
trail_move, using the register equalities of view and the third
projection of view_words at chosen_slot for every successor level.
Add Won.digits for Picked. For every occupied slot use Slot.rec and
view_words to transfer its lo and hi. Its aligned +16 word has low
half r.left by w32 and RecAt.left, so zero extension gives precisely
r.left.toNat for Lower.nonce.

Let D be Attached.Route.depth p l and x its row. At i = D,
chain_slots gives the two frames 2 * walk l x 1 and that index plus
one, by D+1−D = 1. These are the level-zero addresses of pairsOf.
By row_bound, leaves_limit and walk_tip, walk l x 0 is at least C/2.
The equation walk_succ at zero expresses this number as the even
index plus either zero or one. Since C/2 is even in every layer,
the even index too is at least C/2. This proves the tip premise
for either bit choice. Read the chosen left field and the opposite
limbs to obtain the nonce and label conjuncts.

Finally lower_count identifies the PathWire count with D, by cases
on the layer to identify the two row functions. For q < D the index
D−(q+1)+1 is at most D. Apply sibling_slot at that index, then the
universal bound and view_words. The addresses are exactly lowerNode
by unfolding words. The same pairs witness all four conjuncts.
