# CERT.3.2.6.C — density versus the physical coupling

Independent paper audit of Carbon3StageCoupling at 55e8226a09 and
SignLogCapMoment{Cylinder,HTCouple,OwnerCouple}2752 at b3a4551ff4.
Constants measured from those sources. Arithmetic below is exact.

**2.6 SOUND.** Let N = 2^120. The low limb of a uniform word has
exactly 2^136 preimages per value. A residue modulo m has at most
floor(N/m)+1 low limbs, so the ratio to uniform mass is at most
1 + m/N ≤ 1 + 2^(-111) for m ≤ 512. For m = 1 it is exactly one
even with the short tip. Multiply point masses on distinct independent
slots, then sum against the nonnegative integrand. The consumer's
resCoords recurrence charges 2C at each join, zero at leaves. The
three shape bounds in HTCouple give G ≤ 1023·21976 = 22481448.
Hence (1+2^(-110))^22481448 suffices once for the whole tree.
No density allowance is needed on the independent offer summand.
This reasoning applies after exchange and removal of the good indicator,
not to a conditional distribution given search success.

**2.1, 2.3, 2.4 SOUND under their stated replay conditions.** Fixing
a consistent coordinate restriction leaves a full product on its
complement. A stopping transcript determines its own cylinder by
replaying the calls to its end. For the exchange, regenerate active
requests forward from the final ordinal array. Each untouched target
retains the answer written when first used. The first duplicate or
stop is determined by the same history. Undo the recovered disjoint
swaps. This gives the inverse even when the run stops early.

**2.2 NOT SOUND as a deduction from the displayed record alone.**
htScan_reads is a subset inclusion in the wrong direction for the
proof's use of membership. Take the stage times all at the live cut
before the fresh query, with constant success flags true. On a branch
with a fixed pre-query transcript and two possible replies (one fresh
pick, one rejected), the stopped transcript is identical. The subset
condition holds with no new reads, monotonicity holds by equality,
but membership in the fresh event changes. This is a local stopping
model counterexample to the inference, not a proposed installed time
assignment. Require actual query inclusion or separately retain the
reply in the cylinder. Also transport the history, not just existence
of a ready state. The later Cylinder record explicitly addresses
history through hscanAt_local. Check its additional fields at use.

**2.7 SOUND.** For each fixed current tape, reach s ≤ 2C gives child
requests ceil(s/2), floor(s/2) within cap. Factor the two independent
subtree expectations, use the child bounds and average over this tape.
Only the final Levels comparison needs the parent cap. The root step
itself is therefore available for arbitrary demand.

**2.5 and 2.10 NOT SOUND as an identification of full-array goodness
with prefix goodness.** Stop after a first successful offer with an
unused list entry. For a two-entry list with first low limb zero,
unused limb one passes distinctness and unused limb zero fails it.
Both complete the identical observed prefix. The unused ordinal
coordinate is untouched by the exchange. Thus a full-list test cannot
simply be called Good g independently of the auxiliary array. This
witness concerns the distinctness test, not the final moment inequality.

**2.9 SOUND for the fair embedding.** Condition on lower tapes. A
chosen injection of the correct length, including the default on bad
lists, fills distinct coordinates with independent uniform values.
Independent spare entries fill the complement. Average bottom up.
Agreement at rank k additionally needs length and nodup, as required
by chooseInj_good.

**2.8 and 2.11 UNCLEAR for installed costs.** The estimates given
hpart, hdisj and hcost or hdom are sound. HTCouple quantifies over
every initial ordinal tape. TreeSite stores child outputs, not both
hashes of a double tip. One must skip or separately account for the
other word when proving the causal schedule. OwnerCouple.hdom even
requires Goodn on the embedded tape for every spare. A clean observed
prefix does not supply that. Either prove domination for every
completion using only demanded prefixes, or split the expectation on
the enlarged product and charge bad completions there. The latter
needs a matching bad-mass argument. The density calculation supplies
neither missing premise.
