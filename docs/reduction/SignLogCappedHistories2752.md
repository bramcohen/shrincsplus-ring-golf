# CERT.2.4 — remove the extra histories from the dependency path

Paper dependency check for #556. Definitions and constants measured by
source inspection at 7eb999adb9. No VM build or assertion about the
truth of the old HasRows.

## The guard is on the row obligation itself

In SignLogCapTail2752, HasCappedRows allows enlarging the finite table
for each key, message and mark. In ActiveCappedRows.first the quantifiers
over scan index i, paid count j, history fs and environment x are followed
by Active i j and ReadyCap. Only then does the implication demand a
CappedFirstPass for a selected place, eligible stage and arbitrary
replacement table. Active requires j < 15 and i < 2^25 - j * 2^21.
At either boundary loopCapAux returns none without another visit.
Consequently the proof never needs an estimate for a row after a stop.
Do not assign probability zero to a history merely because the machine
stopped there. Its terminal mass still contributes to the tail.

## Producer and consumer agree

* In SignLogUpperAssembly2752, machine_of_owner combines OwnerRows
  with Carry.upper_execution. The local hypotheses are top evaluation,
  pick and stage reach. They do not charge a continuation after a stop.
  rows_of_returned obtains launch supply from the returned top and passes
  these machine rows into rows_of_machine, yielding exactly HasCappedRows.
  SignLogS11Owner2752 supplies topAgreement.returned and
  SignLogOwnerComplete2752 supplies physicalOwners.
* In cap_key_weighted enlarge the union of pool and joint footprint,
  obtaining fp on that enlargement. cap_active_rate consumes fp with
  the stage model. cap_joint_weighted combines this rate with
  cap_conditioned from CapActualCover. Its initial potential PhiR 0 0
  includes stopped paths. Summing over marks in cap_tail_fixed_lt and
  weakening in cap_tail_le introduces no row premise.
* SignLogS11Complete2752 supplies that tail to images2752_complete_log.
  The latter needs only the joint bound at each key and message. No
  conversion to TargetStages.HasRows occurs at the final call.

This removes the need for the uncapped histories even though
ActiveCappedRows.ofReadyPhys offers a stronger sufficient input. The
old images2752_complete_rows wrapper would still require both the old
row premise and the false ActualCover of #576. Track HasCappedRows
and the capped consumer together.
