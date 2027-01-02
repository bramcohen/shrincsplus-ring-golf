# Reader 4.4 and 4.5 audit

Paper c76f7b8d13, checked against integration 7eb999adb9. Paper review only.
All numerical examples below are exact by definition or arithmetic, not timings.

* C1 — SOUND as a request for mask alignment. Signing.digest now uses
  accepted. That change alone does not identify winnerAccepted (Wins) with
  Census.keep. wins_active only gives one inclusion into active. Supply the
  prefix mask and dispatch cuts at the actual observations.
* C2 — SOUND as a missing compatibility condition. NOT SOUND as a
  zero-fee counterexample. defaultTagLeafProjection supplies a zero bid,
  but ReaderService.act checks framing and padding before consulting the bid.
  Take q = Q - 2 = 5, so the suffix has one slot. At its first request
  PhysicalTag.tree starts with padding (pad count 3115008). By at_suffix,
  padding_unframed and equality to the clock query, act returns blank 6.
  In Uniform2752FinalPExtMeterRates row 6 has fee floorQ > 0.
  Thus even with that desk the suffix sum here is castQ floorQ.
  This witnesses the service calculation, without postulating an inhabitant
  of the entire population spec. Moreover hfee is an upper bound on
  the chosen fee by the service sum. A positive budget alone says nothing
  about hη without an event. RemainingReaderHypotheses takes parameters,
  it does not assert existence for every parameter choice. Construct a joint
  instance with routed rows, compatible masks, readout and actual tag replay.
* C3 — SOUND. Reuse the same S.back for indexAt and countedPopulation.
  Total charge cannot imply hKb pointwise (charges 2,0 versus allowances
  1,1). Keep the proof before summation via drawCharge_at, splitting usability.
* 4.5 — UNCLEAR as a discharge. paidSplit locates failure but the failure
  sets still need identification with productFail. Compare receipts for all
  required Fits, not just one reached execution. DirectGate.Fixed alone
  does not establish ProducedAgreement. Release is an input.
* 4.4 — SOUND conditionally for the indicator bounds, usable-subtype sums
  and live budget given the specified seed and fibre bounds. For idle,
  no tag implies unusable by h_usable_tag. For a present tag use
  idle_of_unusable in the other direction. UNCLEAR as a concrete proof:
  suffix fee domination, hit inclusion, seed coverage and link bounds
  are still inputs. A matching accepted mask alone proves none of them.
