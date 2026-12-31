# Nine checkpoints for replay7

Work in Alias29.PairLite.Tape.P1.TrialSeven. The plan maps b=10..2
to chooseMask on the nine old q=7 masks and other inputs to the zero
mask. Use the sheetStep lemma and the q=7, b=10 pilot in ReplaySheet.
This note specifies the continuation and end checks.

```lean
-- chainPlan : Program
-- after10, after9, ..., after2 : Rates
theorem below10 : Below (play chainPlan 7 8 1) after10
theorem below9 : Below (play chainPlan 7 8 2) after9
theorem below8 : Below (play chainPlan 7 8 3) after8
theorem below7 : Below (play chainPlan 7 8 4) after7
theorem below6 : Below (play chainPlan 7 8 5) after6
theorem below5 : Below (play chainPlan 7 8 6) after5
theorem below4 : Below (play chainPlan 7 8 7) after4
theorem below3 : Below (play chainPlan 7 8 8) after3
theorem below2 : Below (play chainPlan 7 8 9) after2

theorem cap16 : opening 16 7 8 after2 ≤ 40926278667237361655 * 16^7
theorem cap32 : opening 32 7 8 after2 ≤ 9868594418877929369 * 32^7
theorem cap64 : opening 64 7 8 after2 ≤ 2754030940138199445 * 64^7
```

The first checkpoint is fromSheet at q=7,b=10 on the pilot's raw
function and sheet. Use firstStep with the plan equality by reduction.
At each subsequent b put n=10−b. Let B be after(b+1), R be
joinedStep 16 b 7 8 B, and S be the evaluated Compact.build 16 b 7 8 B.
Define after(b) by fromSheet 7 b on the chosen mask, R and S. To
establish below(b), apply sheetStep at n. The plan equality is
reflexive, the previous theorem supplies the induction hypothesis,
and the closed wide and local checks supply the comparisons. The
remaining stages have no d≥8 term since q=7. In particular no
approximate Mass.quick tail is needed anywhere in this chain.

Partition the local checks at the following endpoints, with common
outer endpoints 0 and 81. The greedy rule extends each interval
until a new row would exceed 90 selected positions. This limit on
comparisons has no bearing on the proof.

| b | Interior endpoints |
|---|---|
| 10 | 9,19,54 |
| 9 | 9,18,38 |
| 8 | 6,13,28,46 |
| 7 | 5,11,19,36,46 |
| 6 | 4,10,14,23,37,47 |
| 5 | 3,9,12,19,29,39,49 |
| 4 | 4,10,14,22,36,41,55 |
| 3 | 6,13,22,37,47,72 |
| 2 | 51 |

Apply rowsOK_join at the interior endpoints. This gives all 51 local
checks across the nine stages and 9 wide checks, accounting for 3 times
3,985 local comparisons and 9 times 24 wide comparisons. The final
three inequalities are closed tests against the checked last table.
Use the existing namespace PairedLow and statement

```lean
theorem replay7 : ReplayBound 7
```

Take 8, after2, chainPlan and below2. Split the remaining index in
Fin 3. The three goals reduce to the respective cap inequalities.
Switch the two imports in PairedLowComplete and Remaining when
deploying this variant. No change to any other replay price is needed.
The certification is conditional until the numerical tests pass.
