# Mixed fill equality

This specializes the common root lemma of ReaderPhysicalCold2752
at 62e02bb5d with two banks as in ReaderPhysicalSynthetic2752
at eac0ad2db. In the Count namespace use

~~~lean
theorem mixedNode {p : P} {z w : Zeros p} {q g : Hash}
    {o : Owner p} {t : Fin 6} {i : Rank p t} {f r : Fill}
    (same : vectorAt p z q = vectorAt p w g)
    (l : AtRank q z o t i f) (u : AtRank g w o t i r)
    (e : ℕ) (he : e ≤ 7) : f.node q e = r.node g e
~~~

With d the Fin 8 of value 7−e, apply atRankValue to each side
using its actual packet table. Both table equations are reflexive.
Use congruence of the evaluation at o,t,d,i followed by wireLabel.
Since 7−d.val = e, the two projected triples agree.

For either fill the starting absorb is small by smallUnpack. The
second projection of smallWalk at degree e after seven steps is
therefore small. Expand the high concatenation into the sum of
the low 128 bits and the high word times 2^128. The sum is below
131 times 2^121, strictly less than 2^129. Thus the high word is
below two. Applying asTriple to limbsUnique on nodeOf recovers the
original triple from the common projection. For the root use e = 0,
so d = 7 regardless of the capture degree.

## The synthetic quarter

For LocalSeek p y b, Chain.Header p H, owner o, sector t with
ht : 2 ≤ t.val and i : Rank p t, the target for any g is

~~~lean
AtRank g (Ordered.canonical p) o t i (quarterAtRank b H o ht i)
~~~

As in the quarters argument of ReaderPhysicalSynthetic2752,
let c be the first projection of cell o ht i. Since c is a site,
c.val < 4 * owners p. Apply numOwners to bound both 2*c.val
and 2*c.val+1 below eight times the height count. By quarterAddresses
the two loads in quarterAtRank are those of these two indices.
Both are zero by LocalSeek.zeros. Apply quarterRank with the high
bound of the zero triple and its two zero projections. No capture
or endpoint is used.

## Pairing legal quarters

For OrdinaryRows x a, LocalSeek x.p y b, Chain.Header x.p H and
same : vectorAt x.p (physicalZeros x.sk x.h x.p) x.h =
vectorAt x.p (Ordered.canonical x.p) g, take o, ht and i as above.
The physical rank is obtained without endpoint assumptions. Instantiate
Snapshot.ofCopies with before and after both a, the given H and empty
kept set. Its Operands predicate only reads before and header. Apply
beforeOwner, numOwners and physicalRowZeros as in NonceBeforeOwner2752.
At o,t,i use the three conjuncts to apply quarterRank. Thus mixedNode
at zero with syntheticQuarter proves

~~~lean
(quarterAtRank a H o ht i).node x.h 0 =
  (quarterAtRank b H o ht i).node g 0
~~~

For a half rank k and side flag u : t.val < 2 specialize this to
Width.child t u b for each Boolean b and branchIndex u k b. By
definition the cells are branchCell o u k b. In each bank the
negative branch of AtRank gives QuarterAt for this child. When
the two ordered loads of the physical half equal these physical
nodes and the synthetic loads equal the physical loads, compose
the equalities with the two quarter roots. Apply halfRank separately
and mixedNode at zero to get the two half roots equal. This uses
no history on the synthetic side and does not assert that the
two banks have equal quarter operands.

## Connecting the quarter arms

Use the two Arm objects at the same o,i,k,j,n,H from
QuarterPath.fillBorn, with starts s,t and launches u,v.
For a physical owner o and sector t₀ below two, take i = t₀.val,
j = flag.toNat and n = Width.coord k flag at a legal k. The
childFill at this flag is quarterFill with these indices. As in
Snapshot.childSlot, split the Boolean to check the quotient and
remainder after subtracting two, then use Fin.ext on the nonce.

For MixedData at s,t apply move along the copies from both Arm.hold
frames. Keep the two loads from each bank equal to their initial
values, leaving the zero simplification to syntheticQuarter. Use
Arm.left and Arm.right to rewrite registers 6 and 7 in spec.
Each resulting walk starts from its own quarterFill.start. Rewrite
the first projection by Fill.walk_zero, once per degree, and apply
mixedQuarter at the child rank in reverse order. This gives the
right spec root equal to the left spec root. Equality of marks
does not follow, since degree one and degree two both satisfy
the degree bound. Use smallSpec separately in Paired.fillAcross.

## Loads of a half call

Use the common owner o, side t and legal rank i, with actual left
and right child nonce indices l,r given by Width.coord on i. Let
ptr be the half slot address. Assume the two quarter memberships,
both Linked proofs, Paired, and History from the physical bank
to the current physical state. With the two launch memories equal
to their respective current memories and registers 6 and 7 equal
to the two quarter addresses as in HalfPath.call, the target is

~~~lean
(spec g z H (parent o.val t.val) d₂ 0).1 =
  (spec x.h w H (parent o.val t.val) d₁ 0).1
~~~

Here w,z are the launches. This is the half case in
ReaderPhysicalCold2752. At either current state linkedReads with
reflexive metadata identifies the two operands of halfFill.
History.quarterStored identifies the left loads using the common
header. Apply childFill_eq at the two nonce equations. Paired.live
at the two memberships supplies both right-to-left load equalities.
Hence mixedHalf applies. Finally unfold spec, rewrite the register
equations, apply copyLoad on the two memory frames and identify
each load by linkedReads. Fill.walk_zero at each degree gives the
claim by symmetry. The argument permits either or both quarters to
have been present before the current half began.
