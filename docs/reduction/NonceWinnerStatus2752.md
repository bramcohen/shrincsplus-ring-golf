# Paid winner line at 46c6aaf3a1cb6e203b109c6913a0747efb8133c2

All rows below use MemberTab. VM build and final audit of this branch are pending.
Common inputs are Bank.book ⊆ D, installation sites, trialSites inclusion and
(for evidence and agreement) msg inclusion. The population application must
instantiate these on its own D. Write W = winnerOrdered input d f hb Q.

* R.9.3.A/B. paidCells_offer and offered_to_eligiblePaid feed R.9.3.C.
  No extra OPEN hypothesis on the direct rows.
* R.9.3.C. paidInactiveSuccess for offerInputs input f uses
  deterministic_normalized_observation (R.5.4.3.3.7). No OPEN
  observation or receipt hypothesis. Arbitrary unchanged higher is excluded.
* R.13.4.4. winnerEvidence supplies IssuedEvidence and PaidInactiveSuccess
  for directRows W hb on every back. No OPEN mask, replay or routing
  hypothesis there. Applying it to arbitrary S.d still needs S.d = W or
  the corresponding agreement on the relevant fields.
* R.13.7 support. winnerAgreement and winnerRankEvidence need PoolReadout
  on exactly those rows and back. winnerDrawOfPrior additionally needs
  Nonempty R, T.Represents keys and PriorRelease (GrantsOnKept suffices).
  publicCarry_iff handles W3. No global release equality follows.
* R.13.7 population (neon-2). OPEN for W are Room (R.14.1 column law
  and live/mask/fixed compatibility), simultaneous Physical and PoolReadout
  on the chosen back, and the actual release condition above. AtDraw alone
  does not discharge hI_pop, drawCharge_at or hL_pop_of_preExchange.
  R.14.2 gives a joint witness for S.rows, with no automatic change to W.
