# All-row ticket mask (R.14.1)

Fix the sign input, the cover `hb : Bank.book ⊆ D`, a base point
owner `X`, and a base menu `b`. For `t : FixedTickets T a R`
and decoded auxiliary words `v : Words`, define

    allRowMask input hb X b i j t v :=
      AllRow.mask input hb t.2.1.1 { X with seed := v.1 } b (key i j)

The result takes a table of type `Tables D` and a member of `D`.
The raw table is the value of the raw ticket. The seed component
of the words supplies the owner's seed. The salt is used by the
physical installation comparison and is irrelevant to this mask.
The definition applies to every coordinate, including dead rows.
It needs neither an eligibility proof nor a live member from which
to extract defaults.

For the stability equation, fix `i,j,t,v` and write `A(h)` for
`allRowMask input hb X b i j t v h`. Apply `AllRow.stable` at
`t.2.1.1`, the updated owner, `b`, `key i j`, and the site
cover at that key. This gives

    A (overlay (A h) h z) = A h

for arbitrary tables `h,z`. Every argument to the underlying
mask other than its table is identical on the two sides. The
table-dependent menu is recomputed on both sides. In the underlying
proof, `AllRow.sameLabels` obtains the deep-query cover from
`hb` and `Bank.included`, so no extra cover premise is needed.

For safety, let `q : D` and assume `Gen (key i j) q.val`.
A witness of `A h q` is membership in `freeP`. The filter
in `freeP` includes the negation of that `Gen` predicate.
Apply `AllRow.safe` to obtain `¬ A h q`.

The three declarations can replace the local function and the
two anonymous proofs in `DirectColumn.orderedRoom` by reduction.
The parameter `R` can be arbitrary, and the ordered use specializes
it to `Tp (min 4 (Q - 2))`. The arguments to `liftedRoom`
stay identical at this specialization. Its live mask and physical
fixed-table equations are subsequent obligations for the concrete
posterior and reader data.
