# RL-33. Winner log assembly and support restriction

Use ReaderCharge.Log and the WinnerInputs variables from ReaderInstalledSuffixBill2752.
The two definitions have the section parameters used by their bodies.

```lean
def installed_reader : LogReader a Q :=
  logReaderOfInputs a Q low hi input sel proj (S.winnerSpec f ordered)
    (remainingReaderHypotheses_of_winner (low := low) (hi := hi) (proj := proj)
      S f ordered upper_basis h_upper_rows famD famM famA η_ev L_ev
      h_usable_tag h_η_off h_suffix_fee h_suffix_hit h_machine UsE hUsE hL_off
      Nonterm PairEv hcovL hntL hpairL)

def installed_reader_of_release
    (rel : let V := S.winnerSpec f ordered
           letI := V.memberTab
           ReleaseOnBase V.d (bank a Q) Q (sites a Q) V.back V.readout) :
    LogReader a Q :=
  logReaderOfInputs a Q low hi input sel proj (S.winnerSpec f ordered)
    (remainingReaderHypotheses_of_spec
      (winnerDirectSpecOfRelease (low := low) (hi := hi) (proj := proj)
        S f ordered famD famM famA η_ev L_ev h_usable_tag h_η_off
        h_suffix_fee h_suffix_hit h_machine UsE hUsE hL_off Nonterm PairEv
        hcovL hntL hpairL rel))
```

The winner replacement fixes the panels of proj and supplies the same
member table for its evidence and bounds. Feed the remaining hypotheses
on that population to logReaderOfInputs. Its physical reader then uses
that population's transfer together with its bounds at each base tag.
For the release variant choose the upper basis only inside the direct
spec using upperRows_iff_release, then use its remaining hypotheses.
Neither a second projection nor a separate ordering is chosen.

The fibre premises are very restrictive. For any ConcreteDirectSpec
on that same population, project the last three conjuncts of
mass_transfer_and_pointwise_budget. Each installed total D0, M and A
is zero. For example a singleton with M = Z = 1 violates the middle
transfer since readerGamma < 1. This scalar counterexample does not
exhibit a reachable installed hit. Record the zero totals as a separate
necessary condition. No existence of the three families or of a winner
with no hits is asserted. The result is a LogReader, with record factors
still needed to turn it into the final reader.
