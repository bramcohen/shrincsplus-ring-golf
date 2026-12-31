# Per-call bounds and the physical selection at ordinary roots

This supplies the construction at 6.2.2.5.4.1.5.7.1. Work with the
same installed inputs, prefix S and Cert as in
[InteriorRateCertificates](InteriorRateCertificates2752.md). Use a
single fixed history as in [InteriorHistory](InteriorHistory2752.md)
§5. We need a selection for each charged root j<t≤35 and its actual
three-bit flag f. The bound below works simultaneously for all eight
flags. Prices are in numerator units before applying the divisor 2048.

## Check the recorded field

Write r = rates RK PK I. The finite comparison to attach to each
case in the selected plan is

    ∀ t < 44, ∀ f < 8, ((r.slots.getD t []).getD f (0,0)).2 ≤ 65536.

By fold_state the row is the map of second projections from per
on S.take t. Each row has length eight, by replicate at j and
range elsewhere. At j the second coordinate is 65536. At every
other t and f it is vmax v on the actual site list v in that call.
By induction on a list, folding max from any initial value bounds
every member and the initial value. Therefore this single recorded
field certifies all sites read by that call, including indices 44
and 45 when present. No comparison with arrival flags is required.

## Layout and prices

Use the disjoint tags of [InteriorRecordPorts](InteriorRecordPorts2752.md).
At this root include one D, one O and a site for each valid key of
the marker terms, reused across terms. Let Sₜ be the marker sites.
Assign D,O via Target.site with roles direct t and outer t and
position parameter zero. For key (i,x) use role marker t i and
parameter x. Dates are at most t+9≤44. Target.realizes_site
applies by key validity. Disjoint tags give both role implications,
D≠O and exclusion from Sₜ. Projection k to (i,x) is injective
there, regardless of physical point collisions. Extend it by any
key elsewhere.

Use the installed coverage c=I.cover.getD t 0. Set markers to
family k Sₜ (polynomial TK q c), with coefficient Later.coeff at
the shape of each subset. Equivalently start with all valid keys
and prune sites outside the union of that family. Every surviving
term is still admitted, and shrinking the ambient set introduces no
term by the definition of family. The definition of Later.num takes a supremum, while earlyCoeff
sums the matching entries. For a represented set vector_eq
identifies the vector with the shape. Two matching entries would
have equal counts of every power of two, hence the same base-five
key. The distinctness argument of InteriorTariffKeys excludes two
such positions even before converting the list to a finset. Thus
the filtered sum has at most one term, bounded by Later.coeff via
coeff_ge, and equals that coefficient on a represented set because
the supremum also has just that entry. A positive earlyPoly mass
supplies the antichain and size checks and some matching entry,
so its tagged set belongs to the displayed family. On the direct
and outer branches slotMass is either zero or one. The coefficient of D or O alone is
one. Such singletons are disjoint from the marker family. This
defines compatible nonnegative values on the three parts of valid,
with zero available outside. Use the completeness proof of
[InteriorTariffKeys](InteriorTariffKeys2752.md) at this very c.

For the ten v entries set P at local offset a to v[a]/32, or zero
on suppressed sites. This is the undeducted site allowance from
site_bill, before the transport deduction in InteriorHistory.
Leave the rest of P unchanged. In particular a site repeated in
different monomials has one price. The layout may use one flag
per root, since the history is fixed before the selection. Let y
be the list in per. It has length ten since t+10≤45. Each entry
is a maximum of 32 and one or two v entries, so the recorded
field gives marker_cap. Both leading entries are positive, giving
numerator_pos. Use Transform.matched for TK,PK.

For D and O the singleton costs are bounded by v[0]/65536 and
v[1]/65536 since 32·2048=65536. For a marker the site index
is a=2+i. At an endpoint kind r=7−i, so 9−r=a. Otherwise
i≥1 by validity, r=8−i and 10−r=a. The marker list at r=0
uses v[9], and at 1≤r≤7 uses max(v[9−r],v[10−r]).
Thus P x / 2048 ≤ y[2+r]/65536 for every key. This proves
the price comparison before identifying keys of equal kind.

Finally give each site donor S[t][b]/2^25 with b equal to 0,
1 or 2+r respectively. The first projection of per at f is
exactly the numerator vector for Fees.alpha. It has length ten
by the two leading entries and the zip of eight shapes with eight
marker entries. This holds for every flag. Folding the coordinate
maximum by zip preserves length and bounds each input in every
coordinate, by induction on the remaining vectors. Cert at t
therefore gives all three donor inequalities after division by
the same positive 2^25. These are the same donors used by
transport. Applying Layout.priced_sel now works for every J,
including the empty set and sets outside the local sites.

## Numerical replay

Run `python3 -I -B docs/reduction/scripts/InteriorPerCaps2752.py`.
SHA256 of stdout with LF is
`26c02b7727095103dd9c289bc431baac2c137519c108998935d6c943d9da4698`.

The [driver](scripts/InteriorPerCaps2752.py) uses exactly the plan,
caps and prices of [InteriorStrictPairs](InteriorStrictPairs2752.md).
Each selected cap is one case. The site list in InteriorPrices.rates
uses the same start and exclusive end as per. The selected prefix
is unchanged after slot 35. Slot.maximum is max(v) except at j,
where it is UNIT. Thus the finite comparison follows under the
same input identifications. The 9704 cases gave 3338176 non-j
calls, including 1589312 ordinary calls after j through date 35
and 621056 calls at dates 36 through 43. The largest non-j
maximum was 3681 at u=16, q=27, j=4, ordinary branch, e=27,
t=15, f=7. This is a paper replay, with the same separate
kernel obligations as the underlying prices.
