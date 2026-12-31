# One population before exchange

Review of 4.7.2 against ReaderGridTransfer2752 §6 at 339386afd1,
ReaderPoolLaw2752 §7 at 4aec33dc0 and the installed source at
bramcohen/astra-w22-nonce b15134d40. Use the actual expanded
template P and the same background b for all three comparisons.
Assume the representation and Room and physical record premises
of the preceding steps. In particular use the background with the
PoolReadout witness. Changing to an arbitrary fallback on unusable
rows could break the result.

## Recovering the original table distribution

A possible gap in applying Uniform2752NoncePoolReadout directly
is that its last field for the table concerns Draw.lastTable.
The requested law concerns Draw.before. Use the following
statement with the opens of that file.

~~~lean
theorem beforePool {Ω V : Type} {n : ℕ} {D : Finset Query}
    {B : Draw Ω Empty V n D} {a : Adversary size}
    {sites : ∀ sk b, request (installationSeed sk) b ∈ D} {E : Type}
    (u : PoolReadout B a sites E) (i j : Half) (C : B.freeData i j) :
    ∃ p : Ω ≃ Pool a D E, ∀ w,
      B.before w i j =
        install (installationSeed (key i j)) D (sites (key i j))
          (p w).1.1 (p w).2.1 ∧
      B.coins w = privateTape a D E (p w)
~~~

Take ρ from Draw.free B i j C in SignLogInstalledGridFree2752.
Use p = ρ.symm.trans (u.pool i j). For each w put v = ρ.symm w.
At v the two equalities from Draw.free simplify to

    B.before w i j = B.lastTable v i j
    B.coins w = B.coins v.

Compose with u.last v i j and u.coins v i j respectively.
Both projections use the very same v. Using ρ in place of its
inverse would give the wrong argument. The permutation acts on
all Ω. In particular this proof never divides by the live mass.

## Three projections of one finite measure

Put uniform mass on Ω times the two halves, with Ω the full
expanded carrier. Keep all ticket multiplicities. Assume finite
nonempty factors as in SignLogInstalledGridPool2752. Write M for
2^256, simultaneously the number of columns and possible answers.

1. **CM.** For this comparison take the exterior to be the
   expanded point itself, before adjoining the halves. Each
   exterior has weight 1/card Ω and each of its M columns has
   mass 1/(M card Ω). Readiness depends on the ticket and is
   common to all columns. The private coins, layer, suffix,
   tree and labels are fixed at this exterior on their respective
   domains. The two gate projections are hd and hk. One may
   coarsen only while retaining the required common data. The
   count argument in ReaderPoolLaw §7 also gives this directly
   at the member and suffix projection on live rows.
2. **FF.** Fix the column and restrict to usable points for this
   comparison. Template.fibres in SignLogInstalledGridCarrier2752
   provides C. Its point equivalence uses arrange followed by link.
   Each fine index fixes the original member, exchanged auxiliary
   table and residual spare index. The remaining coordinates are
   the whole free word map and the suffix. The words calculation
   uses swap_twice, including coordinates outside D. The free set
   here really is the installed set because fullGate preserves
   the families, layer and key. The schedule proof rewrites by
   hd and hk before identifying the functions on possible tapes.
   The fixed field identifies private coins. Each fine index with
   free set A therefore contributes exactly one point at specified
   words and tape, out of M^(card A + n). Sum over all fine
   indices meeting the coarse class test, which fixes the same
   free set, complement, coins and schedule function. This proves
   the unnormalized identity also for an empty class. Conditioning
   additionally on the CM exterior could fix the realized suffix
   and invalidate this argument. The destination identity uses
   the same planAt and the exchange on this free domain.
3. **PM.** Fix the two halves and multiply their joint mass by M.
   This leaves a uniform mean over all Ω, with no restriction to
   the FF subpopulation. Apply beforePool at this column using
   Template.fibres. Reindex the joint equality test for prescribed
   table g on D and coin prefix c by p. Pool is the product of
   raw tickets, Tables D, private tickets and replicas. For each
   raw ticket and original table the sum over the private tickets
   pushes forward to the mass τ(c) by tickets_mean. Replicas cancel.
   The uniform table coordinate contributes one over M^card D
   for every assignment z installing to g. Summing over raw tickets
   gives exactly their rawMass weights by the same tickets_mean,
   equivalently the grouped raw mean in population_mean. This is
   the physical mixture at g and c with all unusable copies included.

No joint independence between physical words and readiness has
been inferred. Both the choice of b and the installed menu laws
are inputs. SignedRow.poolReadout uses fillFallback at Room to
choose b. If another application chooses b with a stronger witness,
use its own PoolReadout projection. Two existential choices of b
cannot simply be identified.
