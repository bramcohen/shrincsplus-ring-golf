# Row-labelled requests below the shared prefix are absent from earlier paid places

Use `TargetStages.addr` with row numbers 0 for Owner, 1 for HT0, 2 for
HT1 and 3 for HT2. Let `p` be a successful result of `selectPhys` on
history `fs`, and suppose its shared stratum is `s : Fin 3`. A later
priced row has row number `k ≤ s.val`. At shared schedule index `n`
the row number is `s.val - n` for `n ≤ s.val`, with Owner last.

For any earlier failure record `f ∈ fs` and any row number `l`,
`addr k p ≠ addr l f.1`. In fact, equality requires matching constructors.

- For row 0 it implies `p = f.1`. Equal places satisfy `addrEq f.2`
  at every possible failure stage, so that record would cause selector
  exclusion. A successful selector result rules it out.
- For row 1 it implies `p.2 = f.1.2`. Existence of that record forces
  `stratum fs p = some 0`, contradicting `1 ≤ s.val`.
- For row 2 it implies `p.2.2 = f.1.2.2`. The stratum would be 0
  if some branch is shared, and 1 otherwise, contradicting `2 ≤ s.val`.

Since `k ≤ s.val < 3`, there is no top-row case. This argument does not
require the earlier failure to have occurred at row `l`. Every row of
every recorded place is ruled out at the address of the priced row.

If a request `q` has `row2752 q = some (addr k p)`, it cannot occur in
any earlier tape whose non-message requests are permitted at their
actual row addresses: a putative earlier permission identifies its
address with `addr k p`, contradicting the preceding argument. It
cannot occur in the current paid prefix at any higher row `l > k)
either. The latter case follows solely from the distinct address
constructors, even for the same place `p`. A message request is
excluded by the non-message tag, and a common request with
`row2752 q = none` is excluded by the given row label.

For the keyed stage observation, the intended historical certificate
partitions each previously observed query into message, common, a
permitted row of a recorded place, or a permitted higher row of the
current place. The previous two paragraphs turn that certificate into
unreadness for every in-domain coordinate labelled with the current
row address. The argument leaves common and current-row repeats to the
separate replay proof. In particular the first builder call need not
be unread just because it is off-message; a common call can already
belong to the observation.
