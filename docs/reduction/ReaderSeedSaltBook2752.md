# Seed and salt coordinates for the measured book

Let (d_{b,h}) be the installed posterior decoder, with raw table (b),
ordinary table (h), and finite slot set of size (N>0). Write (S) and
(A) for its seed and salt types. The flat marginal gives the same
positive cardinal (L=N/(|S||A|)) for every seed/salt fibre. Positivity
also follows directly by applying the existing `Marginal.slots`
equivalence to slot zero and taking its rank coordinate.

Use the uniform draw on ((S\times A)\times\mathrm{Fin}(L)) for the
measured book. On a fixed raw and ordinary table, its seed/salt
coordinate is the first projection and its slot is the inverse of
`Marginal.slots`. Consequently the decoded payload has the sampled
seed and salt, by the membership proof of the inverse fibre rank.
When the table varies, `Marginal.splitSlots` is a bijection preserving
the raw data and table. Uniform ranks therefore have the same joint
law as uniform original slots conditional on each raw data and table.
Use the installed ordinary table if the original decoder contract
starts from the raw-bank installation.

For a source record index ((b,(s,a,r),x)), first install (b) into
(x) to get (h), then use the book retention at (s) to obtain its
reference (g). The fixed-seed kernel theorem gives
(K(b,g,z)=K(b,h,z)) for every payload (z) decoded from an old rank
in the fibre ((s,a)). Apply `Marginal.seedSaltRankTransport` to
obtain a rank (r') over (g) with exactly the same payload as (r)
over (h). This step holds (g) fixed while performing the
permutation. If a caller wants to permute the entire source book,
it also needs the reference within a fixed seed and salt to be
independent of the rank. Establish that for retention built from
an extra predicate depending only on seed and salt. The snapshot's
stored coin contains the rank, but its reference uses only the raw
table and retained words. Fibrewise permutations then preserve the
uniform rank law conditional on each raw table, ordinary table, seed
and salt.

The concrete book service uses the actual posterior payload decoded
over its own snapshot reference. Feed that payload into the installed
row construction with the reference, the snapshot's chain packet,
and the reached catalog. The service reads that row using
`ServiceRecord.fromInstalledRow`. Given the target injection for
the same snapshot, the service rebase is the inverse snapshot move
followed by that injection. The composed placement address is
therefore this target. The point owner, base menu, game, shell, tree,
bid and ordinary completion retain their existing roles as source
inputs, and the exact weighted destination comparison still requires
the matching destination contracts.
