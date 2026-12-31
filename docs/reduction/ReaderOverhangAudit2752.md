# Which old prefixes are shared

Conditional pass for the restricted comparison in
1.1.1.{5,6,7,8}.7 and its two children at cd0c3acf1.
Use SignLogOrders2752, SignLogCapNondraw2752 and
SignLogCapDescendant2752 at 230eb322a, and R2Enlarged2752
and R3uOrder2752 at a4561e219. The unrestricted reading of
ReaderShortListsLog2752 Theorem 2.2 needs a stronger hypothesis.

## A boundary example

Old and enlarged widths 1 and 2 at two children suffice.
Use distinct labels with tags [0,1] on the left and [1,0] on
the right, and match equal tags. The first two half-steps
give no pair. The third asks for left index 1 and produces
a match with right index 0. Thus a parent with old demand
one can meet it in the enlarged model even though the two
old child prefixes cannot. One can choose distinct decoded
parent outputs as well. In particular the condition
oldCap ≤ zs.length of joinNode_evalPhys_eq_some cannot
justify a recursive upper bound by the old child caps.
The example does not satisfy a separate hypothesis that
the old square at that join already suffices.

## Shared root indices

In the namespace of SignLogOrders2752 the target is

```lean
theorem priced_square (r : Root) (i : Fin 4) (ok : r.Good i) :
    let m := oldWidth i.val
    let n := (data i.val).offers
    (r.order i).take n =
      ((disc r.agree (r.left.take m) (r.right.take m) (2*m)).map pack).take n ∧
    ((r.order i).take n).length = n ∧ (r.order i).Nodup
```

Rewrite the disc with r.square m (2*m) le_rfl. The three
claims are r.priced i ok, r.size i ok and r.unique i ok.
In detail disc_prefix gives the prefix at the two widths,
priced_le permits dropping the outer take at the new offer
limit, and ok.2.2 allows dropping the appended tail at n.
The equality identifies list entries only at indices below n.

For the physical address interpretation use good_descendants
at the same z. With L and R the full mapped child lists, both
lengths lie between m and width i.val. Thus
s = min (2*L.length) (2*R.length+1) ≥ 2*m. The stopped root
retains at least m entries on both sides by its two take
formulas. At a half-step 2*j < 2*m the new left index is
j < m and opposite indices are below j. At 2*j+1 < 2*m
the new right index is j < m and opposite indices are below
j+1 ≤ m. These inequalities identify all shared reads by
newp_even_eq and newp_odd_eq. At any list with record base A
and stride 32, such an index starts at A+32*j, with its final
byte strictly below A+32*m. Relate these natural numbers to
word addresses using the physical layout bound before reducing
modulo the word size. The equality concerns indices, without
assuming equal bases in two memory layouts.

## Beyond the shared prefix

Use rootOf_order_eq_stopped. The physical order is the take
at the current offer limit of the packed disc at s.
disc_take_half freezes it there. Before s, even_lt_stopStep_iff
and odd_lt_stopStep_iff give exactly the new index and peer
length bounds above with actual lengths. At s use stopStep_cases.
If L.length ≤ R.length the next left index L.length is absent.
Otherwise the last left insertion used index R.length and the
next right index R.length is absent. No label is read at the
missing index. If the offer limit was already reached, no
further demand is required. Do not claim the physical list has
the full offer limit from Good alone.

At an interior join invert joinNode_evalPhys_eq_some. For
a demand of d entries within its successful output apply
joinNode_lazy_demand_decomp. At t = emitHalfStep the child
counts are (t+1)/2 and t/2, within their respective lengths.
For d positive the last half-step is t−1 and contributes only
the required prefix of its newly matched list. Recurse on
strictly smaller subtrees at those counts, using unaryStep_take_eq
and the tip prefix equations at the other constructors. The
upper bounds are by the actual new capacities. At the root use
not_ovf_prefix_bucket_le on the full raw lists, because the new
insertion may fall after the old square. A bucket with 256 hits
in the old prefix and one further hit would invalidate an
inference from old bucket bounds alone.

The actual R2Enlarged.flagged test is failure of Good or
overflow on the full children. The owner short event in
ReaderOwnerIssue2752 is equivalent by splitting on Good.
R3uOrder2752.wire_success and ReaderOwnerIssue2752.ownerOfOrders
both use failed_take from failure of the longer order to
failure of the priced prefix. Contraposition suffices. These
arguments compare the lists and valid indices. The simulation
of a concrete machine step with the corresponding list and
heap remains the physical producer's obligation.
