# Mode window for the canonical joint ledger

The canonical ledger has a physical operation for each flag and mode. The
`Ledger.base` map changes only the stored flag number, and `Dated.fill` changes
only its first-date mix. The plain, free, and forced matrices constructed by
`jointLedgers` are therefore still the matrices stored in the filled data.
The mode calculation below identifies the matrix in each emitted local with
the one used by `canonicalNeeds`. This is an exact source argument. It has not
yet been kernel checked on the installed build.

Write `j = c.2.2`, `day = 4*b+l`, and `d = day-j`. The local emitter ranges
over `0 ≤ l < 4` and requires `j < day ≤ j + (if c.1 then 2 else 6)`.
Consequently `1 ≤ d ≤ 6`, including both endpoints. Natural subtraction is
exact in this range, so `j+d = day`. Euclidean division gives
`(j+d)/4 = b` and `(j+d)%4 = l`. The free mode `d` thus decodes to
`(force,free) = (0,2^l)` in `modeForceFree`. This is exactly the matrix
placed in the first local pair by `jointLedgers`.

The optional second pair has mode `d+6`, with `7 ≤ d+6 ≤ 12`.
Here `j+(d+6)-6 = day`, so its decode is `(l+1,0)`. The pair is
emitted only when `x.forced l = some op`; the canonical constructor
returns that `some` precisely when the corresponding arrival site is
nonzero, and its `op` is `buildMatIn` with force `l+1` and free zero.
The plain mode zero decodes to `(0,0)` without a date premise.

The remaining `RawPaid` argument needs a fee comparison for each matrix
inside `n < Gather.size M` and `h ≤ M.l`. Outside this window the
`rawFee` guard yields zero. The `aCore` guard also yields zero, and the
tail filters have no entering index matching `n`, so their sums vanish.
The finite in-window fee comparisons remain open. This mode argument
does not claim `LedgerTests jointLedgers` or a closed security certificate.
