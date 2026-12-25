# Map of obligations 7 to 10 and 14 to 16 onto the Lean names and notes they cite

Status, 25 December: a second reader's map of items 7 to 10 and 14 to 16 of
[CandidateObligations.md](CandidateObligations.md): for each clause, the note or Lean declaration
that covers it, whether every Lean name cited exists under `src` on main, and conventions that
differ. Reading only; nothing built or run, and no judgement of the mathematics.

## Lean names cited by these rows, searched under src

- **Found:** smallBill and largeBill (Alias29ContactsOccurrence 21, 22); deepRate and during (Alias29Balance 11, 12); occurrenceCost and deepAt (Alias29ContactsPartition 18, 15); commonPrice (Alias29Normalize 24); edgeCut (Alias29ContactsWaveCases 31: 69, 73, 74); tableCost (Alias29ContactsBill 11); posted (Uniform2754OrdinaryHistoryProbePickFundedLedger 26); netComputed (..PickGuide 31); totalCost, exactRows, tripleRows, otherRows, gapRows (Uniform2754ChainPhysicalInvoiceSplit 33, 9, 10, 11, 13); Edge.checked and Edge.late (Uniform2754OutsideTripleEdgePrice 65, 78); Sizes (namespace in Uniform2754CompleteSizes 13); frames_tail (Uniform2754RetryFrames 14).
- **Not located:** posted_deep (no declaration and no occurrence of that string under src; nearest names are numerical26 and net26 in the PickGuide and PickNetLedger files); Repair.linear (no declaration linear inside a namespace ending in Repair; the string Repair.linear occurs nowhere under src; candidates are linear in Uniform2754ChainRepairOuterLinear 29, which is a definition in namespace AnyCut, and a private theorem linear in Uniform2754ChainRepairChart 73); a declaration named Deep for the conditional Deep of item 10 (only the namespaces Short2755.Primary.Deep in Split and Trial).

## Item 7: interior three and complete

- **7a** cover actual shape 3, minor and long: tripleRows is shape j 3; otherRows is minor plus long; minor is short and not shape 3 with a witness of size 4 to min(n, 9) (Uniform2754OutsideTripleResidualSplit 10-14); long is fullAt and not short (Uniform2754OrdinarySplit 30). MATCHES the page.
- **7b** including length 10: Sizes.assigned is min(size - 4, 7) in Fin 8 (CompleteSizes), so size 10 is class 6 and class 7 holds every size from 11, as its comment says. MATCHES the page sentence that length 10 is long and class 6.
- **7c** exact weighted rows: splitPrice and splitTotal (InvoiceSplit 17, 35) are equalities; exactValid 15. Covered.
- **7d** total-only re-booking, no per-load legacy cap: Receipt takes totals as fields (Uniform2752Receipt 40-45) and lowBill takes one budget for the sum (ChainPhysicalInvoiceBudget 11, with the comment that no per-row cutoffs are needed). Covered as an interface. The numbers Y and C are not in Lean; they are the pair priced by the worker-three notes (see CandidateObligationsMap.md).

## Item 8: remaining low

- **8a** gap rows: gapRows from gapAt (Alias29ContactsDeepSplit 50); a field of Receipt. No price in Lean.
- **8b** late and edge assembly: Edge.late is the sum over j from 32 of smallBill of the deep cost (EdgePrice 78); Edge.checked is tableCost (edgeRow 0) at most 9199/10^9 (65), the 9.199 of the page; edgeSplit 81. Assembled in lowBill and Receipt.small (Uniform2752Receipt 47-63).
- **8c** missing stops, prefix and tail bills: the row cites no note and no Lean name; only the names above were searched, so NOT LOCATED means not cited, not absent.
- **8d** one guide for the posted four: netComputed guide with numerical26 (PickGuide 46) is used once in Receipt.small. Covered.
- **8e** 0.123 once: appears once in Receipt.small (F + 123/1000) and once in physicalLow (InvoiceSplit 45: warm + terminal + 123/1000). Covered, see E2 below.

## Item 9: M1

smallBill deepRate is the conclusion of both Receipt.small (10^6 smallBill deepRate at most F + 0.123 + Y + C + G + E + 9.199) and physicalLow (smallBill deepRate at most p.total / 10^6). posted_deep and Repair.linear NOT LOCATED, as above. Rounding and the constant M1 = f x 2786.815191 + s x l are on the tables page only.


## Item 10: high D

The same cut in largeBill: this is where the texts differ, see E1. Conditional Deep: no declaration of that name; the consumers found are pricedBalance (Alias29Balance 26-31, hypothesis rest : largeBill (during deepRate) at most d/10^6) and the same hypothesis in Alias29Settled 20, Alias29JoinedPrices 74 and Uniform2753Budget 20. The physical ordered schedule and grouping with one selector: no note or name cited.


## Item 14: excess and scale

The row cites no note and no Lean name. The only pieces read are on the tables page (paired bound at 4379 in Uniform2754PairedLowComplete, Short2755 normalisation 4002). Clause by clause NOT LOCATED by citation; candidates were not searched for.


## Item 15: window budget

Uniform2752WindowBudget.windowBudget (20-27), from HeaderWindows (cap 22451 at 14, pooled 15, windowSchedule 20, poolCost 27) and the nine rows of AllRows.rows (15-17). Covered as arithmetic, with the differences E3 and E4.


## Item 16: program connection

The row cites nothing. From earlier reads, the give-up chain (Uniform2752GiveUpReady, GiveUpFromImage, FreshVisitAvg2, GateAvg) as conditional statements about one piece of it; nothing read connects a priced ledger to them, which is what the row itself says.


## Differing conventions

- **E1** the high bound. The obligations page writes U largeBill(during deepRate) at most D. Receipt.large is 10^6 largeBill deepRate at most D, without during. during sets the rate to zero from load edgeCut (69, 73, 74) upward, and largeBill already keeps only loads above 28. So the Lean field bounds loads above 28 without the cut and the page (and every consumer found) bounds loads 29 to edgeCut - 1. If the costs are nonnegative the Lean field is the stronger demand: it implies what the consumers need, but a D proved for the cut form does not supply it. One of the two texts should change.
- **E2** the retained sum. Receipt.small bounds the sum of retainedAt over 26 rows by F + 0.123; physicalLow bounds the same sum by warm + terminal + 0.123. Same 0.123, two splittings of the rest (F against warm plus terminal).
- **E3** window letters. The page has four inequalities (M/s at most 40000, B/s at most 3200, B + P at most 3200, L + z + B + P at most 22451). The Lean has three hypotheses in a, d, M (a + d at most 22451, d at most 3200, M at most r x 40000 / 10^6). The identification d = B + P and a = L + z is not written anywhere, and the page clause B/s at most 3200 has no counterpart (B + P at most 3200 already implies B at most 3200, but not B/s when s is below 1; here s is above 1, so it is implied).
- **E4** the scale. The page divides by s = K/4002 = 1.4275. windowBudget is stated for the nine fixed rates r of AllRows.rows (1, 1.011, 1.035, 1.093, 1.222, 1.464, 1.884, 2.425, 3.114); 1.4275 is not one of them. So M/s at most 40000 is not literally an instance: either s is dominated by a row (1.464 is the next above) or the rows are per window and s enters elsewhere. The header of the Lean file reads M/s as M at most r x 40000 / 10^6, which identifies s with r.
- **E5** units. Edge.checked is in table units (9199/10^9); the receipt uses 9199/1000 after the factor 10^6. Consistent, noted for a port.
- **E6** complete. In Prices (physicalLow) the field complete bounds otherRows (minor plus long); on the page complete in three and complete is the worker-three pair, and the receipt calls the same row C. Same object, three names (complete, other, C).
