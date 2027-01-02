# Place the actual decoded words at genuine bottom seed addresses

For a fixed key, index the genuine bottom seed queries by locations
with `Installed.form l = .seed`. Send (l) to
`deepQuery (Installed.seedCell sk l)). This map is injective:
equality of the queries gives equality of their encoded cell values,
`cell_inj` gives equality of the cells, and a cell retains its
location. These genuine queries have low byte 231 by `deep_low`
and `encode_eq`. They are disjoint from coefficient queries
(low byte one) and from the genuine message salt queries (low
byte two).

Use that injection, on the actual finite domain, to replace the
ordinary completion at each genuine bottom seed query by the
early decoded seed word at its location. Coefficient installation
leaves the replacement unchanged there by disjointness. The
actual measured table agrees with this genuine completion at the
query by `Book.installed.genuine` and `Installed.seed_gen`.
Thus the measured leaf reads the complete decoded seed word.
The genuine salt insertion can be composed with this
construction. It leaves the seed queries alone, and the seed
insertion leaves the salt queries alone. There is no dependence
on how unused deep or non-genuine queries are completed.

For the source-law check, at fixed raw and column the early seed
array is uniform and independent of the original ordinary table.
The finite chain and quarter composition, even though evaluated at
that seed, preserves the installed table mean for **each** fixed
seed. It follows that the table after that composition and the
early seed are independent when these are the observables. The
restriction of the uniform seed array to seed locations is
uniform, with its other locations as unused words. Swapping this
restriction with the old words at the injected sites is a
bijection, preserving the installed raw fibre because the sites
are away from the coefficient bank. This proves the bottom seed
source factor by replacement, with the old words retained in the
counting argument. It does not assert independence of the final
physical table and the seed after inserting the seed itself.
