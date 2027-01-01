# Message splice invariance for the normalized paid reader

The concrete R.13.2.2 splice uses the same signing input in
`PaidCylinder.paidBase` and the focused owner entry.
At bundle `aad3aa0e2` its exact policy is

```lean
def posteriorPaidPolicy (hb : Bank.book ⊆ D)
    (input : ShrincsGolf.Input legacy2752.sizes .sign) : Policy D :=
  ⟨hb, paidBase hb input, Owner.zeroExit, focusedEntry input, fun _ => False⟩
```

The focused call record obtained from this policy reduces
to `paidBase hb input`. Its HT3 and three lower cylinder
fields are inherited. Its owner field is already the focused
first-exit call with the same `E`, input and zero-exit
predicate.

The footprint lemma and its consequence, in
`Uniform2752.Reader.ConcreteKernel`, are

```lean
theorem posteriorPaidFoot_off_msg (hb : Bank.book ⊆ D)
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (h : Tables D) (d : ↥D)
    (held : focusedFoot (posteriorPaidPolicy hb input) FocusedOwner.E h d) :
    d.val ∉ msgCoordinates

theorem paidDecisions_spliceMsg (hb : Bank.book ⊆ D)
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (h : Tables D) (dummy : ↥msgCoordinates → BitVec 256) :
    LogRows.decisions hb (paidBase hb input) (spliceMsg h dummy) =
      LogRows.decisions hb (paidBase hb input) h
```

For any message query the classifier is framed by
`classify_msg`, and `offerOf` is none by `frame_msg`.
Thus neither `MaskClasses.inG` nor a nonempty
`row2752` classification can hold there. The latter
follows by reducing `kindRow` at framed, since neither
its HT, offer nor owner clause applies.

The extra component of the policy footprint is false.
The chain endpoint case lies in the common fixed set by
`endpoint_fixed`; the HT3 need case lies there by
`top_fixed` on its `J_HT3` index. The fixed set of
`layoutDeep` is the preimage of `G2752`. The next
three cases of the footprint are `Step.need` for the
top, suffix and branch. Each exposes a block index j.
Its subtype requires a `row2752` classification at
that block address. The last case `localNeed` also
exposes a subtype index of the leaf block. Enlarging
the owner's fixed set with deep addresses does not
enlarge the leaf block index type. Thus the same
row classification test applies there. A query in
`msgCoordinates` has a message witness, so each branch
gives the corresponding contradiction.

At a footprint coordinate, `spliceMsg` therefore takes
its original-table branch. Apply `focused_replace`
to the original and spliced tables and use
`Replacement.mask_eq` in the symmetry direction.
This instantiates the checked calls correction without
assuming that the bank excludes message queries. The
carry and concrete panel alignment remain separate.
