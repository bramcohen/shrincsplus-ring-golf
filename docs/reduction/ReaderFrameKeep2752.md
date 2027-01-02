# One retained-place test for a live frame

The strong and rare predicates in
[ReaderFrameAllowed2752](ReaderFrameAllowed2752.md) use the same set.
Write `keep f := Census.keep f.leaf f.branch f.suffix f.top`. The
exact contract is

```lean
theorem allowed_iff_usable_keep (f : Failures)
    (t : DigestP.Carry point2752) (p : Place) :
    allowed f t p ↔ usable f ∧ p ∈ keep f
```

If `strong f`, the posted mask has the four fields of `f) and
`Mask.allowed` is exactly `keep f`. The strong bounds imply the
usable bounds by transitivity of the cardinality inequalities.
If `f` is usable but fails the strong bounds, the other condition in
`allowed` is automatic by `Search.anyPlace`. The remaining
condition is membership in `(Wide.data z).s`, which is definitionally
membership in `keep f`. For an unusable pattern, the strong bounds
are impossible, so both sides are false.

At a live decoded snapshot frame, `frameLive = true` is the Boolean
decision for usability of the exact shifted-table row decisions.
Consequently the condition in `digest_frame_iff_at_pick` can be
stated with membership in `keep f`, without a carry in the permitted
predicate. The carry is still needed to determine which place the
digest picks.

The reached-row condition is separate from this identity. The
`AllRow.menu` active field comes from the physical owner requests.
`Supplier.Cache.active` requires both physical success and no
duplicate labels on its variable slots. The row decisions come
from `LogRows.decisions` on the shifted table. Comparing these
conditions requires the physical row transport, and obtaining
`Source.Wins` in the reverse direction also requires a reached row
with the selected place. Merely identifying the strong and rare
retained sets supplies neither premise.
