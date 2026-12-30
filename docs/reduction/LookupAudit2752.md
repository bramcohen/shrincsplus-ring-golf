# LowRun consumers and the availability obligation

This static audit covers the ReaderFields files at
`a3c9c42c1bef0b84ffcf1f5d21c381bf0d74a860`, identical in
`3f8ec57f0d9c0cd125fe0ae6b190121823c0f303`. The names below refer to
the A5 namespace unless specified. The PairedLowRun numerical files
are unrelated.

* ReaderFieldsTrace2752, TracedSearch.lowRun and Front.lowRun construct
  LowRun. Each requires a ChosenOffer and an actual good tail as inputs.
* ReaderFieldsJoint2752, saved_pair consumes two LowRun witnesses at the
  same start and profile. It opens them only in the low branch i<48
  for low_projection. The upper branch uses upper_pair.
* ReaderFieldsVisit2752, SavedLink includes both witnesses and agreement
  on their common queries. SavedLink.read uses saved_pair to identify
  the saved triple. Visit also requires a table hit, a retained record,
  a kept head, physical execution facts and field alignment. Visit.result
  uses the saved equality with those facts. Visit.same compares two
  executions already supplied.
* ReaderFieldsRows2752, Trial.recorded requires an actual offer and a
  Visit under retention. Trial.offered_of_row consumes this hypothesis.
  payments_of_rows maps an existing payment witness.

No availability deduction from LowRun occurs in these consumers. Its
offer has existential salt and the run carries neither a specified key
nor a table. In particular substituting the constantly absent ticket
table leaves every LowRun assumption unchanged and makes the table-hit
conjunct in Visit false at every key. A supplier has to install rows
and separately provide a winning order for each kept place.
