# Exact upper basis criterion on paid winner rows (R.13.7)

Fix d,hb,Q,sites,back and a PoolReadout u on rs = directRows d hb.
Let B be installedDraw rs Q sites back, b z = (u.index z).1 and
r z h = d.release (indexAt rs Q sites back ⟨z.1,h⟩). Define

    ReleaseOnBase := ∀ y z (hy : B.usable y.1) (hz : B.usable z.1),
                      b y = b z → r y hy = r z hz.

Then (∃ k, UpperRows rs Q sites back b k) ↔ ReleaseOnBase.
Forward, project UpperOrigin.release at y and z. These identify r with
k.release at their common base, by the definition of directSource.
Reverse, for each base c represented by a usable z, choose one such z
and set L c to its release. Else use the constantly false function.
ReleaseOnBase gives r z h = L (b z) even if several usable lifts exist.
Use preBasis PoolReadout.raw L. Apply fromColumns and beforeSource with
directRaw and the just proved equality. This also shows that having d.release
depend only on t.val.2.1.1 suffices, since directRaw identifies these raw
values at equal bases. No uniformity over distinct raw coefficients is needed.

The condition is exact for UpperRows. Testing only a prior history does
not prove equality of functions. For example, over one base and two usable
lifts let the first function always return false and the second be true
only on a nonempty history never queried. Their values agree on an empty
history but there is no common function on the base. This illustrates the
logical distinction and does not assert a particular concrete lift exists.

For S as in NonceWinnerColumns2752, set V = S.winnerSpec input f ordered.
Use V.memberTab, V.rows, V.back and V.readout throughout. With the canonical
bank, sites, trials and messages inclusions, winnerEvidence gives
IssuedEvidence on V.rows, winnerAgreement gives DirectAgreement on V.d,
and winnerRankEvidence gives RankEvidence with that same directCache.
The remaining upper basis and UpperRows pair for these fields is equivalent
to ReleaseOnBase on V. Under it winnerAtDraw gives AtDraw, using V.neFin
and the tag representation. No h_catalog or h_act_sub on V is required.
These statements concern the evidence used by the population estimate.
The separate mass, hit and charge estimates remain open.
