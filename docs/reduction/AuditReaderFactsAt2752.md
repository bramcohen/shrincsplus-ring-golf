# Audit of the owner facts adapter

Conditional pass for §5 of ReaderSyntheticPrepared2752 at
e690de57e. Use the measure files at e690de57e and the order
files at 230eb322a. ReaderMeasureOwner2752 is absent from the
latter revision. The prepared premise and the port coverage
of FocusedOrders2752 are separate inputs.

## Reduction at the installed row

Write C' for callsAt C entry G. At the same hb and p we have

    (Uo₀ hb C').t p x = (p, ownerCarry hb C p x).

This follows by reduction of the first data projection in
Uniform2752ReaderRowsLog. Expanding rec0 uses branch, suffix,
top and rec3. The success selectors and zero tests use the
unchanged ht0 through ht3 projections. No occurrence of the
updated field survives. Alternatively prove the rec0 equality
by cases on C and reflexivity. This is a statement at x on
both sides. No installation invariance of G is needed.

Take U = Uo₀ hb C' in ReaderOwnerIssue2752.ownerOfOrders.
The small argument is precisely model_short hw e. For run
introduce v, good, no overflow and the full-order win. Rewrite
by nb_install hb C' p x v before projecting the dependent pair.
The remaining proposition reduces to p = p together with

    first zeroExit (G p v) (entry p (ownerCarry hb C p x)).

The latter follows by §4 at ready v good ok and the given win.
The function in that win is exactly the second component of
the split followed pointwise by BitVec.ofFin. There is no need
to call failed_take again. It already occurs in the issue
field of ownerOfOrders. OwnerFacts is data, so use a definition.

## Specialization and declarations

For the identity permutation it suffices to compare the two
hashes on the two images actually needed. At a.query p for
a numbered atom use d = a.coord one p. At a draw use d =
hdr.draw j. In either case d.val.val is a leaf query in D.
The index A.inc p x d projects to the same query, by unfolding
inc and coord with identity rho. Apply on_row there, then
A.read_installed at d in reverse. This gives the equality
between extend p v and the installed read at those queries.
Apply focused and the relevant positive E tests. Now atom_read
gives the first split projection and draw_response the second.
This proof avoids a global extensionality lemma on arbitrary
queries. Work with layoutDeep transparent for the projection
calculation as in ReaderOwnerLayout2752.

One source-level integration detail matters. Uniform2752ReaderCarryLog
and ReaderMeasureDescent2752 both declare
Uniform2752.Reuse.Mask.LogRows.ownerCarry at e690de57e. Use one
declaration in a combined build. In particular §5 needs only
the measure version. Derive the high law directly by applying
congrArg Prod.snd to (Uo₀ hb C).t_hi p x y same, as in the
other file. If both files are required downstream, share the
definition by importing the carry file in Descent and removing
the duplicate declaration. The bodies agree. Open LogRows
explicitly for Uo₀ and nb_install in the measure namespace.
