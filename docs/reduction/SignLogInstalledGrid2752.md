# From a placed grid to the capped signer's row reads

At 6ec9f6fc9e, `BootFrame.table` says that word i at 16736256+4i
is 128(i mod 39)+79872(i div 39) for i < 5265. These are fixed
offsets in machine memory. The installed instruction windows also
describe fixed words. Neither is indexed by oracle queries. The
variable row contents are the answers used by `LogRows.oracleAt`.
The equality needed there is pointwise, after the destination
exchange. Equating machine constants to arbitrary hash replies
would be false.

## Statement

Fix one pair, g = G ω a b, g.Δ = Δ ω and g.sk = key a b. Write
F = freeP g.fams g.Δ g.sk, S for the first-read schedule of this
schema, and h = gridDestP Δ d t x G ω a b. For **every** query q,

    h q = fillFree g.T (dest S (fun c : Cells F => g.T c.val) (d ω)) q.

Indeed fillFree of the original restriction is g.T by cases on
membership. Apply `exchange_fill`. A scheduled cell takes its tape
word. All other cells retain g.T. The original placement survives
on prescribed deep, prescribed gate and ordinary background cells,
and genuine addresses retain their originals. This follows from
`place_fill_iff` with I = g.T, since `placeT` fixes a placed table
and the schedule can touch only F. A scheduled free cell need not
equal its original.

Now fix a finite signer domain D, machine input z, place p and
stage k in Fin 4. Set J = LogRows.R D k.val p. For a replacement
v on J, outside table u, tape w and remaining index n set

    y = (LogRows.place J).install u v
    H = LogRows.oracleAt (i := k) (p := p) z n u w v.

For j in J one has H(j.val.val) = v(j). For e in D outside J
and outside the message family, H(e.val) = u(e). Consequently
H agrees with h on this row **iff** v is h restricted to J.
Choose these actual destination entries and u = h restricted to D
to realize every non-message read in D, including all other rows
and the common set. For the message window also assume seed z ∈ D
and take w(i) = h(index z h i.val). Then H(index z h i.val) = w(i)
for i.val < 2^25 − n. Use `prefix_visible`, `noMsgR`, `noMsgC`,
`noSeedR`, the subtype embedding's `fresh` and the empty-cache
extension on D. Outside that window arbitrary message replies can
be hidden. The same outside and tape statements for the full retry
table use `table_visible`.

## Scope and cost

Only fixed bounds such as 2^25 ≤ 2^64 need numerical decision.
Neither D, the salt window nor the 128-bit pair indices are
enumerated. The proof uses a constant number of case splits per
symbolic query and adds no signer steps or probability charge.
The machine boot and code-window certificates are reused with h
as oracle. `BootFrame` alone supplies neither a grid placement nor
a law for v. The row iff is also a test for any separately supplied
installation. Equality for an arbitrary redraw would require the
very restriction equation just stated. This construction does not
prove equality in distribution of the source population and the
grid, the free-fibre mass hypothesis of ReaderGridTransfer §3, or
the mask and selector support hypotheses of the reader.
