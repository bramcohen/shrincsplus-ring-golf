# Use the same fallback for the final score

At 8410d0eee take the opens of Uniform2752NoncePoolReadout.
Fix any installed draw B with a PoolReadout u. The nonce estimates
apply at the fallback chosen with this u. Selecting a second
fallback by Template.realize would supply no equality with it.
Instead undo a free exchange on the domain of the readout.

## Statement

```lean
theorem before_of_readout {Ω V E : Type} [Fintype Ω] [Fintype E]
    [Nonempty E] {n : ℕ} {D : Finset Query}
    {B : Draw Ω Empty V n D} {a : Adversary size}
    {sites : ∀ sk b, request (installationSeed sk) b ∈ D}
    (u : PoolReadout B a sites E) (i j : Half)
    (ff : B.freeData i j) :
    Nonempty (Physical B a installationSeed sites i j)
```

## Proof

Obtain ρ and h from B.free i j ff. For w put y = ρ.symm w.
Define e = ρ.symm.trans (u.pool i j). It is a bijection on the
whole population into the original Pool. At every w the needed
equations for physicalOfPool in SignLogInstalledGridIndex2752 are

    B.before w i j = B.before (ρ y) i j
                   = B.lastTable y i j
                   = source a D E installationSeed sites (key i j) (e w)
    B.coins w = B.coins (ρ y) = B.coins y = privateTape a D E (e w).

Use ρ.apply_symm_apply, both projections of h y and u.last and
u.coins at y. The last table equation unfolds source in
SignLogInstalledGridPool2752. Equivalently, simplify only
ρ.apply_symm_apply in h (ρ.symm w) before composing the two
equalities. Wrap physicalOfPool with these arguments in Nonempty
to eliminate the exchange existential into a proposition.
There is no need to recover the permutation used inside the proof
of poolReadout. Any exchange satisfying h gives the two equations.
For example on three points a cyclic shift ρ has ρ² 0 = 2, so
precomposing by ρ instead of its inverse would compare the wrong
rows for a nonconstant table.

## Application

Use the carrier of [the joint calculation](AuditJointPopulation2752.md).
For E use Replicas in Uniform2752NoncePoolReadout, in order the
leaf ticket, R, table, suffix and spare. Nonemptiness follows by
tickets_pos with leaves_one and rep, the zero index and prefix
for R, zero words, and P.hasSpare. For Ω use carrier_nonempty.
Use P.fibres n b i j at the **same** b on every column. In the
pm subgoal of Draw.transfer introduce i,j and the arbitrary
rational reward F. Eliminate before_of_readout in this equality
goal and apply Draw.physical to the witness and F. For the other
subgoal use Draw.free with the same fibres. This also accounts
for fallback rows, since both equalities above are unrestricted.
With domain, completeness and footprint coverage the result is
the logWin inequality with B.score. The program equality then
gives the required win inequality.

For the path score use the trial keep identity and Draw.score_eq
on the identical exterior and halves. The pre-exchange suffix
and the tag are kept on the original carrier. The reindexing
above is confined to the score comparison. In particular it
does not assert invariance of a tag, of its selector, or of the
recorded history under ρ. The construction adds no security
charge. The Room, trace and return premises for obtaining the
joint readout still have to be met.
