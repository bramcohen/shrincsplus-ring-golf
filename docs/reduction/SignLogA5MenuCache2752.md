# Paired menu cache and fill accounting

Fix height h and use the finite index set Slot h = Fin h.count × Fin 70.
The address of (o,r) is 0x80000+8192o+64r. For o<64 it is aligned to
64 and its whole 64-byte interval lies below 0x100000. For different
owners the intervals are disjoint since 70<128. Within an owner order
by r. Quarter (i,j,n) uses r=5(2i+j)+n<20 and half (i,k) uses
r=20+25i+k<70. These are the actual MenuMiss addresses. In particular
any store at offset 48 is outside every other slot and misses all flags.

Use a finite set L of live slots. For every slot in both lanes the
flag at +56 is nonzero iff it belongs to L. For each slot in L retain
equal MenuChain.load at offsets 0 and 24 and prove the latter's three
limbs concatenate to less than 131·2^121. The two lanes have equal
low 32 bits at +48 for quarters and that nonce is below five. For
halves retain two equal decoded quarter pointers at +48 and +52,
each pointing to a member of L with index below 20. No constraint is
placed on the upper 32 bits of a quarter's nonce dword. A low-word
store need not synchronize those bits. Nor does either lane have to
initialize the bodies of slots outside L.

Initialization uses L empty and Menu.Clear at every installed owner.
A transition to L' containing L preserves live payloads if each lane
keeps each old live slot's dwords. In particular quarter targets of
old halves stay in L'. Retain the flags separately. This permits the
two preparatory writes of the quarter pointers to a cold half, and
the low nonce write to a cold quarter. A completing chain writes
only scratch and its own record. It retains the +48 dword exactly,
sets +56 to 131, and installs its computed endpoint and mark. Two
chains with equal specs therefore certify the new slot, provided the
prewritten nonce or links are certified. Insert that slot in L.
For any intervening operation preserving the entire cache region
take L'=L. This includes a callback by Away and writes at or above
0x104000. The lookup flag equivalence synchronizes both decisions.

For every answer let r be its 64-bit limb at bit 128 reduced modulo
131. Unpack places r above the low 121 bits. The middle low part is
less than 2^57 by its shifts. Split r into quotient and remainder by
128 and add the three limbs with weights 2^128,2^64,1. The value is
at most r·2^121+2^121−1. Both outputs of walk are small by induction
from a small starting triple, since each fresh absorb is an unpack
and a saved degree selects either that input or the recursive mark.
Thus every spec supplies the needed mark bound, even at degree seven
and degree zero. The load at +24 reads offsets 24,32,40 exactly,
giving the opening record bound in both states.

Charge 267 per remaining slot, with potential 267·(4480−|L|).
The universe has h.count·70 ≤4480 elements. A cold fill inserts one
absent element and consumes exactly 267 potential. A hit leaves it
unchanged. If L grows monotonically through any number of other
steps, the potential cannot increase. This accounts for a fill even
when a later insertion or the whole owner request fails.
