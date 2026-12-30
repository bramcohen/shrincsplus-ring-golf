# Selected memory cells and callback order

Work over a retained history r. Define r.nodes g m as the high word
appended to the low word at the selected pointer. Use the owner observed
chain at m for group 0, lower chosen pointers at m+1 for groups 1 through
3, and the saved HT3 node at m+1 for group 4. Read each in the same state
as r.physical g m. Retain the Picked record from the lower walk alongside
its StageReturn.

The two statements replacing independent handoff assumptions are

    theorem Retained.ownerPair (r : Retained x d w z s i) :
        rawPair r 0 (r.nodes 0) (Verifier.LoadedPath.direction r.a)
          (repeats (profileIndex r.a) 0) = r.pair 0

    theorem KeptHead.nextPair (h : KeptHead r) (j : Fin 3) :
        rawPair r j.succ.castSucc (r.nodes j.succ.castSucc) (r.dirAt j.castSucc)
          (repeats (profileIndex r.a) j.succ.castSucc) = r.pair j.succ

For a pointer p the natural sibling value is exactly the value of the
128-bit concatenation, by disjointness below bit 64. For j below 64 the
word mask against 2^j is zero precisely when the quotient by 2^j is even.
Indeed its remainder modulo 2^j vanishes and its quotient is the original
quotient AND 1. Thus ordering chosen and sibling by that parity returns
the original left and right memory cells, in either case.

Owner direction equals the word of x.rowIndex. The route first coordinate
is the low limb divided by 2^29 modulo 64. The limb and the digest low
word agree modulo 2^64, which preserves those six bits. Site reduces again
modulo 2^height where height is 4, 5 or 6 from the profile, so the result
is exactly the owner row. For all four profiles repeats at group zero is
the owner top. Use observed_top there.

For lower groups the verifier leaf index is the row for HT0 and HT2.
For HT1 the two formulas both subtract 480 exactly at rows at least 960.
The first leaf shift and m more shifts give bit m+1 of this route.
For the four profiles, repeats plus one is respectively 8, 9 minus
profile parity, and 8 for groups 1, 2, 3. These are the depths in Picked,
whose register equations now identify both pointers. No assumption on
whether the selected and sibling contents are distinct is needed.

This fixes the memory function used by the local creation statements.
Parent creation, column creation and the saved HT3 endpoint still need
their own arguments.

## Checking the word reductions

For the owner, taking bits 29 through 34 of n means taking the
remainder modulo 2^29 * 64 and dividing it by 2^29. The inner reduction
modulo 2^64 can be erased because 2^29 * 64 divides 2^64 with quotient
2^29. Apply Nat.mod_mul_right_div_self on both sides.

For HT0 and HT2, the 64-bit word value is at most the original row,
which is below 512. For HT1 the bound 992 proves that the word carries
the exact row. On the deep branch n ≥ 960 implies n ≥ 480.
Write n = (n−480)+480 and apply BitVec.ofNat_add. Subtracting the
shifted cutoff now cancels the second summand in 64-bit arithmetic.
