# R.14.1 direct law and consumer migration

At 1fbd8afc18 use the following abbreviations in ConcretePopulationSpec,
with T the same tag law as in fresh', D = domain a Q and

    R := Tp (min 4 (Q - 2)) × Fin dk.N
    E := Rows T a D R
    coins := coinAt T a D R
    orig := originalAt T a D R installationSeed (sites a Q)

Keep live_fresh and Q_fresh. Insert immediately after Q_fresh

    directLaw : Nonempty (ColumnLaw Q_fresh coins orig)

The exact witness in SignLogInstalledGridColumn2752 has fields

    sample : Half → Half → E → Tables D → Tables D
    live_eq : ∀ i j (u : {e // live_fresh e}) z,
      sample i j u.val z =
        overlay (Q_fresh.mask i j D u) (Q_fresh.fixedTable i j D u) z
    law : ∀ i j c (y : Tables D),
      Fintype.card {w : E × Tables D //
        (coins w.1, sample i j w.1 w.2) = (c,y)} =
      Fintype.card {e : E // (coins e, orig e i j) = (c,y)} *
        Fintype.card (Tables D)

Use the all-row sampler of PR 579. For live_eq choose live_fresh
to be the range of liftedMove2752, with the template pulled back
along its inverse on that range. Injectivity gives the unique member.
Then hmask and hfix identify the member template. Prove the sampler
identity by cases on mask membership using the off-mask fixed value.
If using a larger live predicate, prove the identity on the extra
rows too. The permutation establishing law need not preserve this range.
A proof of law only on the range is insufficient.

## Consumers

Measured by scanning all 29273 Lean files in the commit archive for
the three fiber-shift/transport theorem names, projections ker_same,
shifted_live and colLaw, and direct imports of the two wrapper modules.
The five matching files have these roles.

* ReaderMenuMaskStable2752 retains liveCount_le_of_fiber_shift and
  columnLaw_of_fiber_shift as an optional sufficient route. No edit
  to liftedRoom_of_columnLaw. It needs only the law, fresh', same',
  hlive, hmask, hfix and the shared parameters. It passes the sampler
  and full law to room_of_transport with liftedMove2752, its coin proof
  and identity auxiliary permutation.
* ReaderConcretePopulation2752 removes projBase, projBase_indep,
  physical, fixed, allRows, phys_on_A, ker_same and shifted_live
  from the mandatory record. Keep the decoder and its types. Replace
  just the body of colLaw by S.directLaw. Keep room unchanged.
  back_phys_and_readout invokes fillFallback using S.room and chooses
  one pool for physical transfer and readout. Do not reselect a pool.
* Uniform2752NonceWinnerSpec uses record update on d, hmask and hfix.
  directLaw has no dependency on d, so it copies through. The two
  template equalities still use ordered, winnerMask and winnerFixedTable.
* Uniform2752NonceWinnerConcrete uses the updated winner record and
  that record's own back and readout. No equality between choices
  of pools across different records is needed.
* Uniform2752ReaderInputs2752 mentions the old route in its overview.
  Update the overview. The remaining hypotheses still consume the
  shared population, including its transfer and readout.

Keep the normalized calls migration of PR 590 consistent throughout.
The sampler's all-row extension, fixed-coordinate comparison and
permutation remain proof obligations. This is a paper migration,
without an elaboration or build claim.
