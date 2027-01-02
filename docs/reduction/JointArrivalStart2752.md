# Forced operation support (6.2.2.13)

For a varyingSource live edge with code d > 6 put t = codeDay j d.
Then 7 ≤ k.val+t and t < 44. Assume the ledger supplies
(l.ops (t/4) f).forced (t%4) ≠ none for each such day and label
f ∈ labels (t/4). Then InWindow j d c (l.data q c) holds. For
nonzero d ≤ 6 the same conclusion needs no forced flag.

Indeed, unpack support and a nonzero summand of the product mass.
The resulting fill preserves the placement's compulsoryArr. In
change neither a free case nor a missed test can produce d > 6.
The remaining branch has compulsoryArr = some (u,i), j < u.val
and d = 6 + (u.val-j), hence t = u.val. In shared only the last
case can have this field, and its conditional must have succeeded,
giving Helpers.ArrivesAt k r (a i) t.

If k.val+t ≤ 6 then width_pow gives 16·2^k·2^t ≤ 1024. Both
sites at t are strictly below 1024 by site_lt. Adding 1024 and
the target bit yields a number between 1024 and 2048 inclusive.
Reduction modulo 2049 leaves it unchanged, contradicting arrival.
The two maps in Ledger.base and Dated.fill leave the forced field
unchanged. Apply liveDisplacement for the upper window.

At cc52f39bb the 40 source files total 118929 B, 2866 lines,
130.36 CPU seconds by the per-file proxy. Allow 12 further files
at 2973 B (arrival and dispatch 2, arithmetic and lookup 4,
incidence and coverage 4, continuation 2). This gives 154605 B
and 169.47 CPU seconds for this row, 333105 B across four claims
before generators. Six extra files beyond that would exceed
350000 B by 943 B. Validation remains pending.
