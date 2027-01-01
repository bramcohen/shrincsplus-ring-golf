# R.13.2.2 — a replacement lemma for the actual paid calls

## Approach and estimate

Specialize focused_replace once. Use the same result for message
splicing and as an explicit test for a later overlay. This completes
the application in §5.4 of the posterior argument. Source inspection
at a26965a5ae, with the count construction in ReaderPosterior54Repair2752.
All indices are measured from the definitions. The argument uses exact
equalities with zero probability loss.

## Resolve both calls constructions

Fix hb and a signing input before selecting the live leaves. Put
C = PaidCylinder.paidBase hb input. Use the Prep.Measure.Policy

    hb    = hb
    calls = C
    retry = Prep.Measure.Owner.zeroExit
    entry = focusedEntry input
    extra = fun _ => False

and use E = FocusedOwner.E. Call this policy a. In particular no
claim about arbitrary Policy.extra is necessary.

There are **two** focusedCalls definitions. In ReaderFocusedFoot2752
the argument order is E, retry, entry, C. In ReaderFocusedPrepared2752
it is C, E, entry and the retry is already zeroExit. Unfold the two
focus maps at j. Each tests E p ((layoutDeep D).leaf.block p j).val
and returns the same row entry or zero. Thus the owner fields agree
by function extensionality at p,c,v, and the other fields are C's.
That owner field is precisely C.ownerExitOne by unfolding paidBase.
Separately paidFocusedCalls C input = C by paidBase_fixed, including
the three overwritten lower layers. The bank inclusion is an argument
of paidBase, never a Calls value.

Consequently for tables x,y agreeing at every d in
FocusedFoot.focusedFoot a E x, the following hold simultaneously.

* Replacement hb C x y by focused_replace and the equality just proved.
* decisions hb C x = decisions hb C y by Replacement.mask_eq, including
  the leaf field via clearAt and isolated.
* failure hb C (r,sk,x) = failure hb C (r',sk',y) for arbitrary
  r,sk,r',sk' by Replacement.same_failure.
* focusedFoot a E x = focusedFoot a E y by focusedFoot_same. Only the
  footprint at x is needed in the premise.

## Apply to the posterior

Take x = phiShift D book S h and y = spliceMsg x x_dum. Eliminate
the footprint disjunction at d. Extra is empty. The endpoint case
uses q_end at l < 4, a chain packet distinct from the low-byte-three
message framing. The first layer carries j : J_HT3 D. Each of the
next three need witnesses lies in the respective top, suffix or
branch block. The localNeed witness has d equal to a leaf.block p j.
None of these row classes contains a framed message. This argument
uses block membership even when E itself is true at a message.
Thus y d = x d in every case. The third conclusion identifies the
posterior failure mask with the fresh tag mask, including the dummy
secret and changed table. This is stronger than matching usability.

In tagInputs2752 use the four constant wrappers for Ut₀, Us₀, Ub₀,
Uo₀ of hb C. Then productFail unfolds to failure hb C before binding
the selector. The raw member key from before the permutation has
no role in this equality. Apply the carry comparison of
ReaderKernelAudit2752 §5.3 separately. Now both decoded laws agree
at every word, so the selector factors and observation constraints
in §5.10 use the same decoder. Apply the fixed-seed count of
ReaderPosterior54Repair2752 for both bits. For the row count, each
message location contributes its requested fibre size divided by
2^256 times the selector weight, zero for an empty fibre. The dummy
message factor reinstates the full tag table weight and each start
has 2^164 lifts. This is the required tag, start and option product.

## Overlay corollary and limit

For y = phiShift D book S (overlay A h z), suppose the cell
permutations agree. It suffices that for every d in focusedFoot a E x
the common cellSwap d lies outside A. Evaluate both functions at d
and use overlay off A. This test is only a sufficient
support condition, since even overwritten words could coincide.
It supplies decisions and equality of the *new* footprint without
a circular premise. Carry, actual mask stability and the support
test itself remain R.14.1 gaps. No Lean build is claimed.
