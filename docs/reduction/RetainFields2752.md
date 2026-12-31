# Separate receipts for the two retain fields

Target d567274d44 in the Joint2752 namespace of Uniform2752RetainAssembly.
Use SourceFinalCheck2752 from 275c88ebb6 with the proof corrections
through e1a7cf9c0. The four failed prerequisites of the original queue
probe were SourceBlockDigit2752, SourceFixedPowers2752, SourceSleepIndex2752
and SourceTicketSupport2752. The corrected source still needs a queue check.

```lean
theorem terminalOfWalk (walk : WalkNumerators) :
    dutyPrice (Radius.naturalDeck gridUnit) ≤ 117578906 / 10^6

theorem rowsOfDirect (direct : DirectNumerators) : CommonPairRows

theorem retainFieldsOfFinal (h : finalCertificate = true) :
    CommonPairRows ∧ dutyPrice (Radius.naturalDeck gridUnit) ≤ 117578906 / 10^6

theorem retainFieldsOfChecks
    (direct : ∀ t : Fin 28, 3 ≤ t.val+1 →
      zeroNat t * 2^512 ≤ directLimit t * directDen t)
    (walk : ∀ t : Fin 28, 6 ≤ t.val+1 → finalWidths t = true) :
    CommonPairRows ∧ dutyPrice (Radius.naturalDeck gridUnit) ≤ 117578906 / 10^6
```

For each of the 23 walk loads and all three widths apply FixedUnit.receipts
at firstLimit. The cost premise is precisely walk. The budget premise is
first_budget, which holds even for unused loads by floor division.
Apply source_walk to the resulting WidthRows. Independently each of the
26 direct bounds ends at directLimit divided by 2^512. By direct_budget
this is at most pairCap, giving the exact CommonPairRows predicate.

The two projections of final_sound provide these inputs in the order
direct, walk. To admit separate arithmetic jobs, expand List.all on
finRange 28. For each index split finalRow at Bool.and_eq_true. On each
active branch use its own hypothesis, converting the direct inequality
by decide_eq_true. Inactive branches equal true by definition. This
reconstructs finalCertificate without any arithmetic outside the charged
ranges. Only the two fields are exported here, so late and joint can be
discharged independently.

This port proves the reduction conditional on the displayed checks.
Neither checking the imports nor testing the first active load establishes
the 26 direct and 69 width inequalities.
