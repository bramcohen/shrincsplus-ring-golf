# Quiet words for the three named roles at 2752

**The first exclusion holds at every cut. The second exclusion needs
an alignment hypothesis.** Take j.val ≤ 27, write j for its value,
and set

    t = j+1,    r = remaining j = 3−(j mod 4),
    s = alignedStart j = t+r,    h = s−4 = j−(j mod 4).

These are [remaining](../../src/Uniform2754ChainThreeRestart.lean)
and [alignedBounds](../../src/Uniform2754ChainThreeLaunch.lean).
Thus 4 ≤ s ≤ 28. The aligned *miss* condition is r = 0.
The identity s % 4 = 0 holds even for an unaligned miss.

Use `Nm` consisting of the three distinct labels (g i).succ for
i = 0,1,2. Use the encoded sibling path for the near label.
For any trial satisfying the support and event conditions below,
and every selected admitted archive of that trial, the conclusions are

    Quiet s
    r = 0 → Quiet (s+4).

Here `Quiet e` means that for each i in Nm, with

    a = play (shifts b x i),    w = goal B (Coins.shift b T),

we have ¬`Coins.Account.near a w e`. The quantifiers over team,
ranks, bonus b, tape T and seed vector x are those of the trial.
This is the premise for A exclusion and the conditional first-leg
test in [Changes §§4,6](ThreeGridChanges.md). The last section
gives a counterexample to dropping r = 0 from the second path claim.

## Which trial supplies the paths

**From main.** In [Idle's archive construction](../../src/Uniform2754CompleteIdleBins.lean)
the condition before `unite` includes x ∈ piFinset S and the event
P. The test conjoins `Archive.selected` on the shifted paths and
`Archive.admits` on x. At the output of `unite` retain the witness
trial and its condition from `ok u hu`. The projection
`Archive.permitted` forgets the support and event conditions.

**New.** Establish these two support implications for this same
trial, before projecting away its witnesses.

1. The far and middle coordinates land on the normalized old
   markers of date j described below.
2. The comparison near coordinate is at `Sibling w j` at t.

For the original bucket, [Project.Holds](../../src/Uniform2754ChainThreeAtoms.lean)
implies `Holds.left`, `Holds.middle`, `Holds.right` in
[Pins](../../src/Uniform2754ChainThreePins.lean). For an entire
trimmed product use the inclusions in the corresponding assigned
supports of [assign](../../src/Uniform2754ChainThreeAssign.lean),
then the near image on the third coordinate. Alternatively include
these landing facts directly in the comparison event. The projection
of a single bucket proves nothing about unrelated trials. For the
comparison archive the selected paths must be the ones with this
near coordinate. The counting, event transport and injectivity of
the near replacement are separate from quietness.

**From main.** At B = 0 use `normalizedMark` and `Journey.land` as
in [archived](../../src/Uniform2754ChainThreeMarked.lean). The target
is `goal 0 T`. For general B require the two landing implications
relative to `goal B T`. They also follow by common translation from
the normalized picture if the origin of every helper is displaced
by the same amount as the target. At date d this adds 2^d times
the displacement modulo 2049 to both sites, preserving the marker
equation and the sibling equality.

**New.** Transport the landings to the displayed shifted paths.
By [swapBack, swapBit and swapSite](../../src/Uniform2754ChainRepairShuffle.lean)
for B ≤ 44, the target origin is unchanged, directions agree below
44 and sites agree through 44. The helper origin is unchanged by
`rotate` and the same site conclusion holds. Every date used in
the landings is ≤ j+2. There is no rank condition in either
landing or in `near`. Once these facts hold, the path proof is
uniform over the selected admitted archives.

## Far and middle

**From main.** The [initial markers](../../src/Uniform2754ChainThreeCarrier.lean)
and the option checks in `farGuide` and `middleGuide` give

| Role | Generation a | Offset z | Grade |
|---|---:|---:|---:|
| Far | Triple.far shape ∈ {0,1} | 0 | a |
| Middle | 1 | 1 | 1 |

For each role `z ∈ options 8 a (width a)` and its site at t+a
equals `Partial.target (Partial.frame w j) a z`. Thus the witness
z gives `inGroup` at j.

**New.** Make a [Visit](../../src/Uniform2754ChainRepairPhysicalRepeat.lean)
u with block h, slot j mod 4 and grade a. Its date is j, below
36, and the grade is at most seven. The first disjunct of
`Hybrid.kept` gives `u.holds aPath w`. The block here matters.
The archived account stores date j using block j and slot zero.
Changing to h and slot j mod 4 preserves the date in `kept`.
[absentVisit](../../src/Uniform2754ChainRepairPhysicalNear.lean)
now gives ¬near at h+4 = s.

**New.** For the second word assume r = 0. Use the actual prefix
marker with z < size a, or [Visit.stamp](../../src/Uniform2754ChainRepairPhysicalTiming.lean).
By [Flex.delay](../../src/Alias29PinFlexFresh.lean) every laterSite
of this marker has date at least j+10 = t+9. Unfold `near` at e = s+4.

* A Used at d ∈ [e,e+4) gives an alias by `usedAlias`, hence
  a laterSite at d ≤ t+7.
* A now visit v with block e supplies by `Visit.stamp` a marker
  at v.date of generation l equal to v.grade, or v.grade+1
  with positive grade. It gives a laterSite at v.date+1+l.
  For grade zero l = 0, so this is at most e+4. Otherwise
  `Visit.now` gives slot+1+grade+1 ≤ 4, again at most e+4.
  Thus its site date is at most t+8.

Both contradict the delay. Applying `absentVisit` twice would
require a second actual visit, which is unavailable.

## Encoded near

**From main.** `Holds.right` lands on the endpoint support. Its
marker offset is the full size. In particular the strict inequality
needed by `delay` is unavailable. At generation zero, with the
target fixed at zero, the endpoint can be at 1025 at t with
outgoing bit one. Its unused child is 1, the target sibling, so
the original helper can be Used there.

**New.** Use the [encoded image](ThreeGridChanges.md#2-departure-credit-and-dormant-image).
With y the sibling at j and q the rank of the prefix code, the
image starts at (y−q)·1025^t modulo 2049 and its first t bits
encode q, where 0 ≤ q < 2^t. Thus its site at t is y by
2·1025 ≡ 1. Equivalently use the auxiliary ticket with the target
prefix and complemented turn at j. In either representation the
relative site is 1−2·(w.dir j).toNat, so `Released a w t 1` holds.

**New.** Let e = s, or e = s+4 with r = 0. In either case
t ≤ e and e+4 ≤ t+8. A Used in the word supplies a Demand at
distance at most seven from release, contradicting
[ageNarrow](../../src/Alias29ContactsDemand.lean). A now visit
has a stamped marker at site date at most e+4 by the same grade
split as above. [Partial.limits](../../src/Alias29PinSite.lean)
for release radius one requires distance at least ten. This
excludes both alternatives of `near`.

## Consumption

**From main.** [Lane.honest](../../src/Uniform2754ChainRepairPhysicalPoolView.lean)
says A implies near. Apply `viewFits` and `follow` in the backward
calculation to obtain honesty on the selected paths.

**New.** Quiet s discharges `excl` for all three roles. At an
aligned miss a named initial B has only two possibilities in
[Operation.advances](../../src/Uniform2754ChainRepairPhysicalPoolRule.lean),
since s < 32. It is a late mark or an idle step with next lane A.
Quiet (s+4) rules out the latter. Count distinct late marks to get
ℓ ≤ marks−early for [SuffixNamed.cutStep](../../src/Uniform2754ChainThreeSuffixNamed.lean).
For r > 0 take ℓ = 0 exactly as in `namedB` of Changes §6.
`cutZero` gives the unrestricted revised table. No second
quietness premise is needed in that branch.

## Why a general second exclusion fails

Take j = 8, t = 9, r = 3, s = 12, width 16, shape 2 and four
original helpers. Use target owner and turns zero. One helper
follows the target everywhere. On the third word give target
and helper indices 235 and 0 in [middle](../../src/Alias29Alphabet.lean),
with digits (1,0,3,8) and (0,0,4,8). Elsewhere give them equal
rank indices and identical guard data. The helper sends successfully
before j, loses at j, and succeeds at every later ordinary date.
Its identical endpoint supplies the guard.

Pack each named owner above its first nine chronological bits,
earliest bit high. Take codes 514,513,513 and next bits 0,1,0.
At t the sites are 514,513,513. No named helper visits or sends
to 1 at j and the original children do not cover both 2 and 3.
Thus `First` holds. At t+1 the sites 1028,1027,1026 are precisely
the reversed frame targets at generation one with offsets 0,1,2.
Set the near turn at t+1 to one as prescribed. Give the inserted
carrier owner zero, nine zero bits and then one. Its head is
`prescribed`. The ordinary helper supplies every remaining test,
so take atom (0,none). This checks `Holds` and the ordinary suffix.

From site 1028 at date 10 choose the far helper's next eight bits
to encode 128. Its site at date 18 is

    (1028 · 256 + 128) mod 2049 = 1024.

The next bit one lands at 0, a target child. Hence `Used` holds
at 18 in the second word [16,20). Encoding near or swapping the
last two bits leaves this far witness intact. This disproves the
path implication from `Holds`. For any trial retaining these paths
under the hypotheses of [draw](../../src/Uniform2754ChainRepairPhysicalDraw.lean),
`Pays` supplies a nonempty collection of selected admitted archives,
and the same Used witness applies to each. A stronger event that
omits the example would need its own exclusion argument.

[Replay the prefix and site arithmetic](scripts/ThreeQuiet2752.py)
from the repository root.

    python3 -I -B docs/reduction/scripts/ThreeQuiet2752.py

To compare both output lines with the [replay manifest](replay.toml), run

    python3 -I -B tools/replay_notes.py ThreeQuiet2752
