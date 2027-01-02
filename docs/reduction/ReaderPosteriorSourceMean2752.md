# Common source expectation for the measured and installed rows

Before a physical column is selected, consider any rational observable
(G(b,x,p)) of the raw table (b), original ordinary table (x), and
posterior payload (p). The weighted measured base expectation of
(G) using the reference service agrees with the uniform installed pool
expectation using the original decoder. Here the service must use the
record's original-table completion as in `ReaderOriginalPosterior2752`.

On the measured base use the whole-base rank permutation. It keeps
the raw and ordinary tables, preserves the weight of every index,
and gives exact equality of the decoded payload with the original
decoder. Reindex the finite weighted sum by the permutation. At fixed
(b,x), reindex the independent seed/salt/rank draw by
`Marginal.slots`; its inverse is the fibre inverse used in
`SeedSaltBook.decode`. Thus the result is the uniform original-slot
mean at (b,x). The terminal block gives the uniform ordinary table
mean. The root gives `Root.prior unpackCoefficients (b,())`, which
equals `rawMass unpackCoefficients b` by the definitions and
(|\mathrm{Unit}|=1).

The installed `Sampling.Pool` with rank `Fin dk.N` consists of the raw
tickets, ordinary table, coin tickets, and original slot. By splitting
finite product means, the coin-ticket factor disappears in this
observable because it is independent and nonempty. The raw-ticket
mean is precisely the sum against `rawMass` by `tickets_mean`.
The ordinary table and original slot have exactly the remaining two
uniform factors. This gives one common source expectation for all
(G). It also applies to `Rows` that prepend an independent tag
ticket, for observables ignoring that tag, by the same product-mean
argument. For observables depending on signing private coins, tags,
or actual physical tables, the appropriate joint information must
still be supplied.
