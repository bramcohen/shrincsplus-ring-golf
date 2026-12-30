# Carrying both bucket tables through owner traversal

For each root child j use an existential common array of 128
lists and terminal addresses. Require Buckets at cells of
headPtr s j, and At A c j for every member. This is enough
for the physical comparison. In particular an exhausted root
row always goes back to idle. Every new root supplier then
comes from a freshly committed child. Its tag and cleared
successor were proved at the pending cut and the tag survives
the helper. Within a rejected bucket the cursor identifies the
remaining chain and no scan reselects a head. Thus no global
classification of old elements by tag is needed here. This
would be insufficient to claim a distribution on lists.

Use InitialPair.buckets and empty membership at count zero.
Layout.address turns At into the concrete record form for
headWrite and Spacing.opposite. The same At gives level zero
for every selected member. During transport it suffices that
the head pointer stays fixed, the initial cell and each
member's +28 pointer have equal loads before and after, and
counts do not decrease. Induct on Chain, using membership in
the original list for every tail node. The terminal array
remains the same, so its pairwise inequality is immediate.

For unchanged heap memory specialize this result using the
lower address bound on every cell and record. This covers
cursor changes, callback plus reload, and the frame-only END
store. In the pending child write, earlier record links survive
by Pending.prior, the head cells cannot intersect the pending
slot by spacing and capacity, and all frame dwords survive.
During a tip or a deep append the active index is greater
than both indexed children. Both head arrays and the two
lists are below its START by the extra 512 bytes of spacing.
Use the old-record and frame guarantees on that lower region.

For an accepted helper, use headWrite for the changed table
and Spacing.opposite for the other. On the updated list the
new member is at slot c j by AtAppend.addr and Layout.address.
It satisfies At with the incremented count. All other members
transfer by count monotonicity. Compute these new memberships
before transporting through the frame-only commit, using the
immutable A rather than the intermediate END. HeadRoom and
Spacing move by START and LIMIT preservation. In the rejection
case the helper heads to Miss and no directory is required.
