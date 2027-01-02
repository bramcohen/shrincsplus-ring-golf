# Permitted places for the fitted frame

This argument extends the parser comparison in
[ReaderFrameDigestLayout2752](ReaderFrameDigestLayout2752.md). It
identifies the pointwise premise still needed to identify a service
digest with the fitted frame decoder.

For a pair `b`, word `w` and place `p`, let `picked b w p` mean
`Uniform2752.Digest.pick (TopTokens.mark b) w = some p`.
If this holds, the initial limb test succeeded. Repack that accepted
word using the fitted layout identity. The place read by
`Draw2754P.read point2752 w.toFin` is the first projection of that
repacked packet, so it is `p`. This argument needs no property of a
mask and no assumption on the normalized pair.

Let `f` be the actual row decisions and let `t` be the actual carry.
Define the permitted predicate at a place `p` by

```lean
def allowed (f : Failures) (t : DigestP.Carry point2752) (p : Place) : Prop :=
  if h : strong f then p ∈ (Strong2754P.postedMasked point2752 (quietScan t) f h).m.allowed
  else if z : usable f then p ∈ Search.bare.allowed ∧ p ∈ (Wide.data z).s
  else False
```

For the normalized pair `b`, the exact decoder statement is

```lean
theorem decoder_isSome_iff_pick (b : Node × Node) (f : Failures)
    (w : BitVec 256) :
    (decoderP point2752 (quietScan (pairCarry b)) f w).isSome = true ↔
      ∃ p, picked b w p ∧ allowed f (pairCarry b) p
```

In the strong branch the option is present exactly when the fitted
check succeeds. Apply `check_iff_pick` at the posted mask. In the rare
branch the conjunction is the fitted check at the bare mask and the
membership test at the fitted read place. Forward, use
`check_iff_pick` to obtain a picked place and then the read-place
identity to transfer the membership proof. Backward, use the picked
place and both memberships to establish the two Boolean tests. In the
inactive branch both sides are false. The identity
`(screened f x).isSome = f x` follows by cases on `f x`.

For a snapshot, let `w` be the ordinary observed word at the cell,
let `f` be its actual row decisions at the payload's seed and let
`r` be the actual `posteriorRowWith` record. The reference word is
`w` by `reference_frame`. The shift leaves the carry unchanged, and
`source_pair_carry` identifies that carry as `pairCarry r.signing.pair`.
The service guard is equivalent to existence of a picked place satisfying
`r.signing.accepted` by unfolding `Signing.digest` and
`Digest.Payment.held`. The picked place is unique by injectivity of
`Option.some`. Consequently, equality of the service and fitted frame
outcomes is equivalent to

```lean
∀ p, picked r.signing.pair w p →
  (r.signing.accepted p ↔ allowed f (pairCarry r.signing.pair) p)
```

If there is no picked place, both outcomes are empty and the displayed
condition is vacuous. Otherwise the two guards reduce to their
respective membership tests at the same place and the present outcomes
both contain `w.toFin`. Apply `digest_frame_iff` to conclude.

The construction of `posteriorRowWith` sets the accepted predicate
to `source.Wins` at the query domain. That definition quantifies over
actual reached rows. The pointwise equivalence above leaves a precise
physical-reach obligation. In particular, the existing implication
`wins_active` to `source.menu.active` cannot establish the reverse
implication even if activity equals the permitted predicate. As a
logical example, an active singleton and the empty reached set satisfy
`wins_active` while their predicates differ at the singleton.
