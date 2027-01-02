# Transfer supplied residue cutoffs to the installed catalogue

Let two catalogue child lists be `L` and `R` and let `φ` project a
label to its residue. Assume the catalogue comparison agrees with
equality after applying `φ`. At any half-step, both versions obtain the
same presence or absence of the new child because mapping commutes
with indexed lookup. For a present child, the compared prefixes of
the partner list have the same length and corresponding entries.
Each filter decision agrees by the comparison hypothesis. The
number of matches discovered at this half-step is therefore the
same. Inducting on half-steps and adding the new counts proves
preservation of discovery counts under the two list projections.

For cutoff `t ≤ 2*C`, the catalogue `disc` only sees the first `C`
entries of each child list. Use `Root.square` or `disc_trunc` to
replace both with their `take C` lists. If the projected truncated
lists equal the two residue tapes of length `C`, the two discovery
counts at each such cutoff are equal. This comparison permits
larger installed lists after the priced prefixes.

Take `φ` to be `shade m` regarded as a finite residue. When `0 < m`
and `m ≤ 512`, `Upper.agrees_eq` identifies the installed comparison
with equality of shades. An internal output `labelDec a` has shade
`(a.toNat % 2^120) % m` by `label_mod`. A tip can be short-decoded,
but its parent modulus is one by `tip_modulus`. Both its projected
shade and its raw answer residue are then zero. Thus the identification
of an observed final answer with its catalogue record supplies the
corresponding residue coordinate. A two-hash tip uses the final answer
for this data coordinate and its earlier answer for scratch.

Suppose the ideal residue half-steps through `2*C` supply at least
`T` matches. The stopping clock `reach rho T` is at most `2*C` by
`stop_bound`. At the equality endpoint it supplies `T` by assumption.
At a smaller endpoint, if the count were below `T`, `lt_tauH` would
put that same point strictly before itself. Thus the cutoff supplies
at least `T`, and the projected discovery identity proves the
catalogue's supply inequality used by `CatalogueClock`.

To supply all frames on an observed signing cylinder, apply this
argument to the old prefixes of the model lists and their matched
ordinal answer tapes. The remaining obligations are the per-site
identification of those answers, the old-prefix supply condition at
the recursively assigned budgets, and their distribution on the
refinement. The result here is the deterministic count comparison
needed between those obligations and the installed search.
