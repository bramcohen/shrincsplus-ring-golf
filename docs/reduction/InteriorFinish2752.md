# Shared finish calculation at 2,752

## Approach

The slot certificate already checks 44 charge rows. Keep these
unchanged. Reuse flagSite from InteriorSlotCost2752 for all
ordinary sites of the arrivals and fronts, in particular at
sites below ten. For the two terminal rates use the packed
guard calculation proved in InteriorTransportReuse2752.
Provide both explicit and computed table interfaces.

## Estimate before Lean

There are 176 arrival reads at 44 sites. For a triple there
are two further sites per flag and otherwise nine. The two
front intervals partition the indices from j+1 to stop,
exclusive of stop. They may have an empty second part.
The terminal part uses the two flags 3 and 7, site 44 and
block 11. In band zero, the previous ordinary site evaluator
visits all-zero transport for positive sites 7,8,9 at four
arrival flags and eight front flags. These 36 visits alone
are comparable to 1.5 of the slow early slots measured in
InteriorSlotCost2752, or about 1.5 seconds. The new method
reads at most 53 groups of ordinary sites plus two packed
guards. Target under 0.5 s with explicit tables. With computed
tables budget a further second, as in the combined slot test.
Compare all 194 outputs to the reference and retain separate
figures for supplied and computed tables.

## Math for the proof

For each ordinary site, at any block and flag and with tables T,
flagSite equals siteF and then siteT with terminal false. Rewrite
each occurrence under the maps, preserving all ranges, both
ceiling divisions and the cut. This substitution has no table
hypothesis. At the terminal site 44, for triple flag values 3
and 7 as well as any other flag, the basic and direct terms and
the rounding depend only on the supplied parameters and lag.
The guard amount equals fast FG true on the incoming vector
exactly by reuse_eq and I.tables true = FG. The incoming
vector in siteT is definitionally the same by incoming_eq.
The ordinary shortcut in siteT is impossible with terminal
true. Therefore substituting reuse into the guard site gives
the same result for every selected vector, even outside the
packed digit limits. Large entries trigger the exact fallback
proved in the transport module.

Consequently the explicit-table finish agrees with finishT
on the sole hypothesis I.tables true = FG. Supply bandTables I v
as the explicit tables and use finishT_eq on I.tables false = FN.
This yields finishF_eq for the unchanged charges, fronts,
arrival ordering and both guard rates. The proof is a single
functional substitution per kind of site. It needs no
iteration over the slots and no reduction of table literals.

## Check

All 194 values on the first band agreed with the Python
reference using finishFT, finishF and finishT. After warmup
the respective kernel times were 239 ms, 1.11 s and 2.68 s.
The test used load 21, u = 16, e = 4, j = 1, triple false.
The combined cached file, including the transport and grouped
price proofs, peaked at 6528608 KiB. The three closed checks
used propext only. The general proof used standard axioms.
