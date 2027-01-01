# Chain release and paid cache locality (R.13.4.4 integration)

For direct data d and readout u define ChainReleaseLocal d hb Q sites back
inside u on the same usable pairs y,z, place p, equal readout bases and
equal hashes on Away p in D as DirectAgreement. Denote the two cacheMenu
values by l,r. Require only that for q with (Physical.actualUpper l.keep).chain q
and every history es, l.upperRelease es q = r.upperRelease es q.

Under DirectAgreement, CacheLocal for these direct rows and the readout
base is equivalent to ChainReleaseLocal. Necessity follows by projecting
the last component of MenuMatch.upper at es. Conversely markedMenu gives
MenuMatch p l {r with upperRelease := l.upperRelease}. Reuse its first
five fields by reduction, since slotInfo is independent of upperRelease.
For each chain query compose the upper triple equality with equality
fixing the first two components and replacing its last component by
function extensionality on ChainReleaseLocal.

For winner rows use exactly the proof of winnerAtDraw with CacheLocal
instead of the basis and UpperRows, and then this equivalence. Thus
winnerAtDrawOfRelease takes representation, messages, DirectAgreement and
ChainReleaseLocal. A uniform d.release, i.e. ∀ i j, d.release i = d.release j,
suffices by evaluation because directSource, ordering, catalog and winner
installation preserve the release field. In particular a data constructor
may choose a single release policy before the draw. This is not an assertion
that changing that field preserves agreement or any cost bound. The
equivalence concerns this CacheLocal proof route only.
