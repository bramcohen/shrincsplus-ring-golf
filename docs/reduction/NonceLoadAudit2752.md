# Audit of the legacy Load cut

Conditional pass on ReaderLoadCut2752 at c8fae0282. At 445934e31
the type of images2752_security_of_bills asks for the reader itself
and the two bounds as stated in the proposal. In its original scope
the exact proof of close_without_old_forecast is

```lean
  images2752_security_of_bills
    (fun a Q lo hi => Classical.choice (reader a Q lo hi)) low high
```

For each admissible a,Q apply choice to the supplied Nonempty proof.
The two bounds pass unchanged. The callee provides KeygenFloor.hkg
to Narrow.security_images2752_rankStep. This proves only the indicated
implication. Actually constructing all three inputs without the old
evaluations remains mandatory.

At cae8a714ff remove all seven results in Uniform2754Certified,
including checkedSizes17, checkedValues17, checkedSizes18 and
checkedValues18. Their four exact types agree with the first four
arguments in threeOK_given. In ReplayThree eliminate the successful
Boolean disjunction into indices 16,17,18. For the first two indices
pair h17 or h18 with the row proof obtained by cases on the three
widths and application of v17 or v18. At 18 use the supplied pair
unchanged. This is precisely threeOK with four constants abstracted.
It cannot close an unconditional threeOK call. The proposed consumer
cut therefore matters. For example Ledger2754.joint uses checkedMixed,
flexible uses the four evaluated inputs directly and Route.funded
feeds funded_execution even if replay via route21 has been dropped.
Keep Policy.mixed, the Certified type and the generic Ledger definitions
used by the live route. Neither the proof above nor the name scan
certifies the declaration closure.

I reran the LC script with the S sizes and the original observed
rows. The digest and both totals match. Full LC deletes 887283 B
gross. At 821747 B net replace the entire 618000 B row 16 of
SourceStructure, crediting only 203747 B more against that portfolio.
Keeping 17 and 18 yields 634485 B gross, or 568949 B if retaining
the entire 65536 B allowance. That is 49051 B worse than row 16.
No savings for wrapper pruning or launch regrouping are needed here.

With the launch count frozen as in NonceRestGate, the body savings
are 24213.82 or 17365.49 CPU seconds respectively. Product plus
uncovered work then has 31111.4047575 or 24263.0747575 CPU seconds
less 7373 times the untimed residual rate. Do not add any earlier
Load speedup. Dropping 106 files can further reduce ceil(n/12)
from 738 to 729, worth 51.84 seconds only if the schedule realizes
it. Source and timing credit require a successful queue test including
the real suppliers and retained axiom reports. No Lean was run here.
