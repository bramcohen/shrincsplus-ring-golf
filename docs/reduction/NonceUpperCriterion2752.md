# An exact test for upper_basis and h_upper_rows (R.13.7)

Fix direct data d, hb, Q, sites, back and any PoolReadout u for
the corresponding installedDraw. Neither the pool nor its index
is chosen by this argument. A usable copy z includes both halves.
Write t(z) for indexAt on the usable exterior, b(z) for
(u.index z).1, and r(z) for d.release t(z), a whole function on
history and query. The following are equivalent.

1. There exists B : Physical.UpperBasis (PoolReadout.Basis a E)
   satisfying UpperRows on this exact draw and b.
2. For all usable copies y,z, b(y) = b(z) implies r(y) = r(z).

Proof. UpperOrigin.release applied on each side equates r with the
same B.release at the given basis coordinate. The release projection
reduces through directSource, MenuSource.build and the cache install.
Conversely at each inhabited b choose a usable copy over b and return
its r. Use the constant false function at an empty b. Condition 2
identifies this choice with r at every usable copy. The raw table
coordinate is already correct by directRaw. Thus beforeSource and
fromColumns give UpperRows for preBasis PoolReadout.raw and this
function. The empty support case does not require a default member.

In particular it suffices that d.release respect equality of raw
table and coinAt on the two members. Indeed directRaw identifies
both raw tables through b and memberTape followed by u.tapeAt does
the same for coins. This holds by reduction for a constant release
and by congruence for any policy on those coordinates. No change to an
existing release is licensed. If two usable copies at one b carry
different Boolean releases at a common history and query, evaluating
the equality there is a direct contradiction. Thus these inputs
cannot be discharged for arbitrary release data by raw agreement
alone. Apply the criterion directly to winner data when needed.
Issued evidence, rank evidence and the link-event estimate are
separate inputs.
