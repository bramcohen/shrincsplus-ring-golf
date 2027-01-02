# R.12 and R.13.2.2 — canonical chain coordinates for paid calls

Paper for f490388a8905af3ce8f8badea8637b0502dc5871 and the seeded
count modules at 5589af2dead83d7f0a9a27ed372ea9bbd2eff796. Address
bounds and definition names measured from those sources. All counts
and equalities here are exact. This is a proposed proof-side change
to the coupling, leaving the signer and verifier alone.

## Why the extra coordinate change

Uniform2752ReaderEndpoints.tau reads q_end, a zero-operand query.
The actual chain reads its scheduled packet on mixed raw h. In
NonceUndo the value of feedAt is the value of the ordinary hash
at this scheduled packet. NonceInstalledPosterior.shift is only
phiShiftEquiv for quarters. It fixes chain queries, so applying it
does not by itself justify the canonical endpoint assertion of
ReaderRowsLog2752 §2. We give the needed permutation, including a
way to avoid an extra equality between two different packet encoders.
Module names starting with Nonce omit Uniform2752.

## Undo is a permutation of tables for fixed raw

Fix Bank.book ⊆ D, raw r and H : Tables D. Write h for the extension
by zero, s for allSched 0, and u for UpperWalk.undo r h D. Define

    M_H = Chain.finite 0 (u.reference hb) hb
    U_r(H)(d) = H(M_H d).

M_H is the permutation of D from ReaderMeasureLayers2752. It is
involutive for **fixed** H. Its underlying query is unmove r h d.val
by sameMove in NonceUndoWalk, since permutation evaluates to move.
Thus U_r(H)(d) is h(unmove r h d.val).

The retained field of u is exactly d ↦ some (U_r(H)(d)), and its
other fields are independent of H. Hence U_r(H) = U_r(G) implies
equal undo snapshots by function extensionality, then M_H = M_G.
Apply the table equality at M_H d, rewrite M_G and use move_twice
on both sides to get H(d) = G(d). This proves injectivity. Use
Fintype.bijective_iff_injective to obtain the table equivalence.
It is unnecessary to prove that recomputing M on the output gives
the original M.

For k < total, s.d0 k has class k by hd0 and allSched_cls, so it is
in D by the bank argument in referenceAt. Evaluate unmove at that
coordinate to get

    U_r(H)[s.d0 k] = feedAt r h k.

Here brackets suppress the domain proof. This is also the calculation
of distinguishedAt. By fedMixed every query of allTrees 0 at this
class receives that reply on mixed r h.

## Place the distinguished words at the actual tau coordinates

An optional **fixed** permutation avoids any need to show directly
that s.d0 k, defined by kth on the zero oracle, is the query q_end.
Use the following endpoint list:

    l = 0,1,2,3
    0 ≤ n < treesL l,  0 ≤ i < leaves l,  0 ≤ j < 3
    c = 18 + l % 2 + j,  a = stop l,  k = idxL l n i c a.

All these queries are in D by endpoint. By classify_chain as in
endpoint_fixed and the definition of clsK, q_end l n i j has class
k. In detail, the four tree counts in order are 1024·512·412,
512·412, 412, 1. The leaf counts are 512, 992, 512, 412. The
column ranges are 18–20 on even layers and 19–21 on odd layers.
The terminal step is 52 or 41 respectively, with width 54 or 43.
The shorter layer-3 column zero never occurs. The reductions modulo
2^64, 4096 and 32 leave all three indices unchanged.

These indices k are distinct and below total. Indeed for fixed l
the class lies in the half-open interval starting at base l n
of length perTree l, then within that at offset i · perLeaf l
of length perLeaf l. Inside the leaf use the successive boundaries
offL l c and offL l (c+1) by offL_succ. The positive lengths and
offL_mono separate columns. Across layers the intervals are
consecutive in the order 3,2,1,0 by start and total. For a Lean
proof one may split on l and use the resulting constant coefficients
in these bounds.

For each listed k swap s.d0 k and its q_end, both as elements of D.
All swaps are disjoint across k since both ends have the same class.
An equal-end swap is the identity. This defines an involution J
on D, for instance by selecting the swap indexed by the query's
class when listed, otherwise identity. Put

    V_r(H)(d) = U_r(H)(J d).

Then V_r is a table permutation and V_r(H)[q_end l n i j] is
feedAt r h k. This is a word equality before applying project.
In particular no claim about the injectivity of project is needed.

## Support and visibility

Both transformations fix every unclassified coordinate. For equal
values on classified coordinates the two mixed hashes are equal,
so the same unmove function is used. The output classified
coordinates then agree, by movedClass and the class preservation
of J. By parsedK and class_cell, classified queries have low byte
0 or 4. In particular V_r commutes with spliceMsg, including when
the dummy words are arbitrary. Apply the equality to V_r.symm
of an arbitrary table to obtain the inverse commutation as well.
Both directions preserve each message coordinate.

Take the combined equivalence

    P_(r,S) = (shift a Q S).trans V_r.

Its output is Y = V_r(phiShift S H). Since phiShift fixes classified
coordinates, its mixed hash is the original one. Thus the tau
identity above uses h itself. On all the allowed owner reads of
#679, Y agrees with phiShift S H: publicAt includes cls = none,
and ring queries have byte 231. The same holds on the HT3 topPacket
queries by their classifier. No commutation of two arbitrary
table-dependent permutations is being assumed.

On a tag target x use the carry

    C_r(x) = carryOfTop r (V_r.symm x).

By inverse commutation and carry_splice this is invariant under
message splicing. Also C_r(Y) = carryOfTop r H by cancellation
and carry_shift. Thus the carry seen by the service remains the
one for the genuine normalized scan of #678. On equal target,
raw and seed, apply V_r.symm and then #667 to recover the entire
ordinary table off the message image. This recovers equality of
the ordinary inputs used in #676 without assuming that a scan on
the canonical coordinates equals the scan on the original ones.

## Count and installation

In NonceInstalledPosterior let the decisions argument be Y, so it
now takes raw too. Keep the kernel on ordinary H, observedWords on
H, and the same old ordinary carry (equivalently C_r(Y)). Supply
the new functions to posteriorDecodedKernel and posteriorKernel_flat.
Their pointwise seed marginal still gives exactly N / |SeedWords|
slots per seed for every fixed raw,H with the new decoder size N.

Use P_(r,S) at fixed raw and seed in place of shift in the
freshness reindexing and ReaderInstalledSeedMass2752.moved. In
particular the latter equivalence is the product of identity on
the dummy and P_(r,S) on the ordinary table. Its observedWords
equation follows by message preservation and msgWords_phiShift.
For fixed target the equality spliceMsg Y dummy = target gives
the same decisions by paidDecisions_spliceMsg and the same C_r
by the preceding paragraph. This is exactly the pair of rewrites
in the positive branch of the mass sum. There is no extra
multiplicity. Reindex separately inside each raw summand.

Use the same Y for rowShifted, outputEvent, checks and installedFresh,
and C_r on the target side of targetDecoder, seededSelector and
the slot alignment. In particular change the target carry at the
probability and leaf interfaces too. The row count, salt and
fiber factors then use the same reindexing as before. Keep the
lifted MemberTab on the original ordinary table H. The failure
function on the tag key still takes the canonical table as input,
so no raw argument is added to the four constant W-row functions.

This supplies the mathematical change of coordinates. The Lean
specializations including the new raw parameter, Room and population
assembly still require integration. The endpoint word equality does
not yet identify the machine's stored triple, establish a paid
success cylinder, or prove the two sign tests of #678.
