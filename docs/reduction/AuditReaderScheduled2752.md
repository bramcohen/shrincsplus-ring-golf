# Audit of Scheduled for actual return sources

I checked the Scheduled reduction in NonceBuilder2752.md against
76e3ec6df. It holds for the member-indexed source. In the following
statement use the Scheduled definition there.

    (hb : Bank.book ⊆ D)
    (t : Member F T a D R)
    (w : Trial Empty)
    (fit : (returnSource rows rules hb Q t).Fits D w) :
    Scheduled t.val.2.1.1 (ordinaryHash t) w.h

In particular no indexAt witness, history equality or assertion of
eligibility of w beyond fit is needed. The choice of t must precede
the two Fits quantifiers.

## Projection check

Write s for returnSource at t and take the gate G and signing r
from fit. Set d = r.menu s.menu s.hash. Then

    d.chainPacket =
      (UpperWalk.undo t.val.2.1.1 (ordinaryHash t) D).packet hb.

To check reduction follow this projection from outside in.

* Signing.menu in ReaderInstalledPanel changes payload. SignedRow.menu
  in ReaderInstalledExpanded changes point. The inner menu comes
  from compiled in ReaderInstalledCompiled, whose only changes to
  input are keep and fixed, and whose other update is tree.
* scanRows is poolRows on scanInput. sourceRows at t calls
  MenuSource.build on the ordinary table t.val.2.2.1. The outer
  Cache.install in ReaderPhysicalLocal changes profile, cap, active,
  visits and hidden. Its argument already has chainPacket set by
  build in Uniform2752NonceColumnMenu.
* build takes the raw value of its MenuSource. The updates of
  grantInput, examinedInput and vectorSource preserve raw. Thus
  poolInput supplies exactly t.val.2.1.1. The hash argument of
  undo is extend D ∅ t.val.2.2.1. This is ordinaryHash t.
  Proof irrelevance suffices for the bank inclusion.

This also checks that replacing the cache's success test does
not affect the projection when the same installation fields are
used. The test may change other hypotheses in a counting argument.

## Direction of the read

In the notation of Uniform2752NonceTopTrace.trueLeaf instantiate
a and keep with fit's Attached and Keeps, h with s.hash and H with
w.h. Compose the projection above with recover on undo, supplying
undoPlaced for every classified step. By congruence at q followed
by UpperWalk.fixed at the supplied allTrees membership and cls
equality, d.chainPacket q = q. Here the membership already has
the right type, so omit firstTree entirely. The cls equality also
makes (d.upper s.hash).chain q true. Use the left summand for
Physical.actualUpper, then Physical.mem_upper in the reverse
direction. Bank membership is hb (UpperWalk.bank (UpperWalk.step
ck)). The remaining Presc after if_pos is the **inverse** of
d.chainPacket q = q. Thus upperRead concludes w.h q = s.hash q,
exactly the orientation required by Scheduled. The two CoeffAt
premises are fit.2.2.1 for the two trials.

## Limits of this audit

Builder.result in SignLogRetainedBatch uses Shared only at the
last rewrite by sh.2.1. Dropping that rewrite leaves groupedAddress,
st.word and words at the original source, as required. The leaf
counts 512, 992, 512 have quotient and remainder (42,8), (82,8),
(42,8) on division by 12. The step counts follow from
(12+9)·(54−1) = 1113 and (13+9)·(43−1) = 924. The largest
evaluation point is 22·11+21+1 = 264.

These checks cover the source projection, Scheduled, the initial
builder extraction and these counts. They do not certify the
remaining physical chain induction, the arbitrary-flag packet
identities, tree bounds or reached seed identifications.
