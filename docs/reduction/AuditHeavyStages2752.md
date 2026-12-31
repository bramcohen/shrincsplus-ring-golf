# Heavy census supplier audit

I checked the 196 stage-five and 25 stage-six entries by tracing their
families back from the consumers in HeavyStepCensus2752 at d16ed5760.
This is source inspection. Stages on implications cover just the
implication. The original endpoint and date books are in scope here.
The alternative projected arithmetic needs its own assembly.

## Corrections to apply before crediting construction

* 3.2.1.2.1 is a precondition of FirstCover.first_row. The actual
  call for the nonspecial rows still has to project the lower bound
  from live and convert q<46 to q≤45. Similarly 3.2.1.2.2 needs
  (mem_range.mp hj).trans (by decide) at Tariff.quoted. Count these
  two specializations at stage three if tracking the call itself.
  At af03faba0 FirstBooks.verified and Q29 through Q45 .known
  with Wave.valid and witnessed scans provide 3.2.1.2.3.1–2.
  For .3 use exactly TK and Recorded.weight_positive at b24ab5a60.
  An arbitrary Tariff has no weight field. Tariff.tape_feasible
  proves feasibility given fresh membership. It does not supply
  the physical cap. The physical, directed and overall budget
  premises are separate under 3.2.1.
* 3.3.2.3.1, .2, .8 and .12 should be stage three as constructor
  steps. HeavySlotFacts declares these fields. It has no constructor
  for this instance. In the last function of Offer use early and
  mode directly. For positive use 0 < 29 ≤ q. For tests substitute
  I.e = e from the chosen inputs and use the outer tests on l.
  Do not transfer them to an arbitrary sample with the same mask.
  The application in charge_offer supplies cohort_modes to the
  function only after Offer has been constructed.
* 3.3.2.4.11.9 is the implication Picks.bundle in HeavyHeadPickBundle.
  Lot and Uniform are provided for on paper in .11.1–4. The fields
  below .11.9 follow directly from that definition, including
  small_vector and cover. HeavyHeadPhysical proves edge_nn, edge_le,
  fee_nn and fee_eq, covering the arithmetic of 3.3.2.2.2.5 and
  3.3.2.4.1, .7.6 and .9 conditional on the physical definitions.
* Upgrade 3.2.3.3 for the original endpoint set via transportSpec_all
  in Uniform2752RetainedTransportAll at 1b6c24256. The cited Check
  file alone only gives spec_of_triples. For 3.2.3.2 use
  selection_all at e9265d769. rowB_eq at 3ebc95883 checks the 20
  rates, leaving 3.2.3.1 frontCheck open. In 3.2.3.6 the concrete
  source is Uniform2752RetainedConcrete at b24ab5a60, in particular
  all, budget_bound, quoted, early_quote and middle_quote. The last
  two still assume complete and physical. At 2c1b0c3c0 words_complete
  and Concrete.physical_of_tables reduce these to the three fields
  of Recorded.Tables. No split row follows from the budget alone.

## Middle at aa5d12e5a

FirstSource.dates and gates supply the date and gate inputs.
FirstSource.as_books consumes RequiredBooks. position_books applies
Run.cost_from_books on the selected timeline. Run.from_provider
uses rows_of_live and the supplied Provider on the nonempty fibre
before charge_offer and common_charge. Thus 3.3.3 is conditional
on 3.3.2. In particular the schedule arguments of physical_schedule
come via common_schedule. The Required input of record_intervals
is handled in HeavyRunRequired. These intermediate arguments do
not add a second independent book. For 3.3.4 the final identity
is ticks_eq in HeavyDateCompact. FirstSource.middle applies
middle_of_books with RequiredBooks and Bounds on compactTicks
of the same install. change_bound also needs Bounds. The five
comparisons in 3.3.5.1–5 remain separate.

## Last eight dates at aa5d12e5a

For 3.4.1.1–2 use fourth_heavy and close_heavy in HeavyBaskets
and history_bound in HeavyPhysical at stage five. The former
handles m.val<8. In the remaining case history_bound derives m=8
and uses the tail. The split is necessary even at j=36.
For 3.4.1.5.1–3 see singles_bound, pair_bound, direct_bound,
idle_le, modes_le, mode_total, split_count, column_le and
step_growth. For .6.1–2 see two and width in HeavyFinalProfiles.
The actual replay_loss uses dual_loss with funded_of_growth and
step_growth. replay_pay needs only a nonnegative additive allowance
and the zero branch. A bound on the number of padded keys in .5.4
is unnecessary for that implication. Do not credit it as proved
by the definition of roundingAllowance.

HeavyEarlyFinal.earlyTicks_bound starts at physical_joint.
paired_eq uses result_eq and final_of_paired uses late_exact.
The outstanding supplier besides HeavyFortyTable.valid_bare is
3.4.4, one cut per width and load common to all eight dates.
The packed evaluations and upper comparisons alone cannot supply
it without the numerical witnesses.

## Main assembly

At 9b5586cc3 partition and date_partition are generic identities.
They permit the selected flags directly. heavy_of_retained explicitly
constructs Pointwise using the three restriction lemmas and finalDate.
Its four arguments are exactly 3.1–4. physical_direct cancels the
middle spill, arithmetic_direct uses sub_le_iff_le_add, and
heavy_of_pointwise combines them. No extra probability hypothesis
is hidden in 3.5. The separate spill is counted once.
