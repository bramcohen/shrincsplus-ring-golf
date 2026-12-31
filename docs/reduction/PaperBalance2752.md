# Evidence inside the projected balance

At f7cc838a2 the forecast divides into 1920786 B of identified
whole-file replacement purchases and 32361423 B of projected or
unresolved net charges. Its separately identified paper reserve is
2762287 B, already included in the second number. Compare the
StepCensus2752 versions at d36296ba6 and 5d0481bd9 by row ID using
docs/reduction/scripts/PaperBalance2752.py.

| Component | Forecast B |
|---|---:|
| Remaining stage 4 paper prices | 2727335 |
| Former stage 4 prices now at stage 6 | 34952 |
| Other conditional charges and allowances | 29599136 |
| Total projected or unresolved | 32361423 |

The 2723 current stage 4 rows comprise 2098 direct R or G prices
and 625 Z entries excluded from the paper subtotal by RoleComparison.
The latter carry no independent paper debit here. Among 22 promoted
rows, 15 in section 1 account for 27840 B and seven in section 7
account for 7112 B. The section prices did not change. Promotion
establishes stronger evidence, without subtracting the original
price or proving the same bytes were used by int3m/n.

The remaining 2727335 B split as 1367676 in OtherFTS (sections 3,6),
1218236 in Reduction (1,2,4,5,9), and 141423 in Programs (7,8).
These are allowances. The cost of the actual proofs is unknown.

## Largest paper groups

Partition by the first four ID components, leaving shorter IDs
unchanged. Count only direct stage 4 prices, including descendants
even when a parent is further along. The sum of the first three is
981209 B, exceeding the conditional gap. Eliminating their entire
cost is not a candidate saving. A shared implementation would need
its own measured price and a check of every remaining obligation.

| Group | Charged rows | B | Obligation |
|---|---:|---:|---|
| 6.1.3.2 | 70 | 484889 | Check finalWidths across loads and widths |
| 6.2.2.5 | 97 | 296212 | Produce finite alphabets and quotes for supported traces |
| 6.2.3.2 | 76 | 200108 | Bound the 75 pair terms |
| 1.1.1.13 | 90 | 144768 | Supply grid and population hypotheses |
| 3.3.2.4 | 81 | 75925 | Construct rates on the same representative |
| 4.2.1.2 | 33 | 56817 | Preserve the focused footprint and decision |
| 5.1.2.6 | 64 | 53824 | Prove room for the transported member and tag |
| 1.1.1.14 | 27 | 46400 | Transfer the log win through the readout |
| 3.3.2.3 | 45 | 42498 | Supply compatible reference family facts |
| 4.2.3.1 | 33 | 32593 | Couple tag tickets and pool with the frozen record |

No raw replacement sizes follow from a stage 4 tag. In particular,
the projected gap cannot be treated as the total outstanding work.
