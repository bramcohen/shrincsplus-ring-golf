# Map of obligations 1, 2 and 17 onto the Lean names they cite

Status, 25 December: a second reader's map of items 1, 2 and 17 of
[CandidateObligations.md](CandidateObligations.md), the rows the three earlier maps
([items 3 to 6](CandidateObligationsMap.md), [items 11 to 13](CandidateOrdinaryMap.md),
[items 7 to 10 and 14 to 16](CandidateReceiptMap.md)) did not cover. Reading only; nothing built
or run, and no judgement of the mathematics. With this page every row of the obligations page has
been mapped once.

## Item 1, candidate law

The row cites no Lean name. What is on main for it is the namespace `Uniform2752.Digest`
(`Uniform2752DigestLayout`, `DigestCensus`, `DigestRates`, `DigestFrame`).

| Clause | Where | Status |
|---|---|---|
| 1a support | `good` (three limb quotients below 12896, 16773, 33546 and the combined quotient below 5713 × 75723), `Accepted`, the dimension lemmas | found |
| 1b tags | `Token = Fin 75723`; `Mark = Packet → Token` | found |
| 1c copies | `DigestCensus`: 197 × 64 × 2^46 × 255^15 × 16773 | found |
| 1d draw | `pick`, `selected`, `law`, `accepted`, with `layout : Accepted ≃ Packet × Token` | found |
| 1e group weights | `rawMass`, `mass`; `last`, `last_bounds`, `suffix` | found |
| 1f starts, words, clocks | ranks and route appear as packet fields; nothing in the four files is called a start or a clock | not located (not searched further) |
| 1g selected against tag-inclusive acceptance | `acceptance` is the selected one: `acceptance_eq` gives 2^81 × 39 × 135 × 255^15 × 16773 × 5713 / 2^256, with K and without T. It equals acc(K) of the tables page (4992 = 2^7 × 39, 2160 = 2^4 × 135). The tag-inclusive quantity, 75723 times larger, has no name in Lean | found, one side only |
| 1h raw caps kept until an explicit scaling | `caps` (acceptance at most 1320465/10^11, reuse at most 683/10^16) and `floors` are unscaled probabilities; the row does not say whether these or the unit caps of the tables page are meant | ambiguous |
| 1i at K = 5713 | the layout module's header says the candidate signer's agreement with this layout remains to be shown | law on paper digests, not the signer's law |

## Item 2, common receipt

Covered by `Uniform2752Receipt`: `Receipt`, `Receipt.small`, `Receipt.deep` (both raw deep bounds
as one conditional theorem, which is the row's second clause). The cut form of the high bound is
now on main (`largeBill_during_le`, `Receipt.largeCut`, `ReceiptCut`), so the convention E1 of the
[receipt map](CandidateReceiptMap.md) is settled: the page writes the cut form, the Lean header's
table the uncut one, and both are true statements about different fields. The six bounds are
fields; no price is proved.

## Item 17, completeness and moment

Cited and found: `frames_tail` (`Uniform2754RetryFrames`), `Uniform2752RetryH` (`H`,
`H_recurrence`, `tail`).

| Clause | Where | Status |
|---|---|---|
| 17a indexed prefix resampling with the paid charge in the frame | `RetryPrefix2752` (`Rates`, `limitBy`, `exhaustBound`, `tail`, `resample`), `PaidPrefixRefresh.resample`; the frame is `Digest.skip_le` and `step_le`; the paid chain is `Uniform2752PaidRatesTight` (pointwise) and `Uniform2752PaidFromAvg` (average) | found |
| 17b the table H into `frames_tail` | `RetryH.tail` applies `frames_tail` to H; `RetryPrefix2752.tail` applies it after `limitBy`; used by eight importing modules | found |
| 17c stationarity and retention | nearest: `Access.Moves` and `Prefix` in `RetryPrefix2752`, the `keep` field of `RunJob`; not cited by the row | not located |
| 17d candidate damage and cost, key split, cutoff | no name cited; candidates read: the key event in `gives_up_joint_of_image`, `Uniform2752TopKey`, `Uniform2752ShortCost`; not checked to be what the row means | not located by citation |
| 17e image transfer | `CandidateImage`, `gives_up_joint_of_image`, `Uniform2752ImageAbstract2`, `Uniform2752LoadedOfImage`, `Uniform2752TraceImage` | conditional on an image nobody has supplied |
| 17f neither a fixed-hash rate nor a fixed-hash cost is a premise | matches `Rates` (both rates are prefix-weighted averages) and the average fresh-visit form; the pointwise chain, which does have a fixed-table premise, is still on main beside it | found |

## Differing conventions

- **F1** skip constant. `frames_tail` and `RetryH.tail` ask s at most 1 − 1/120000. `DigestRates.skip_cap` proves 1 − 1/81920 for fewer than 26 failures, and the `RetryH` header quotes the 2,753 closed form with 1 − 1/131072. Three constants; 1/81920 is the strongest and implies the one used.
- **F2** retry constant. `frames_tail` asks one r at most 1/10^10 for all slots. The average form takes the rate at a ceiling depending on the history length, about 2.6 × 10^-11 at 26 failures (the reader's arithmetic), so the constant form follows, but H is then used with the worst slot for every slot.
- **F3** slots. `RetryH.tail` and `RetryPrefix2752.tail` are at 2^25 attempts and 26 slots; one example file is at 25.
- **F4** two bridges. `Uniform2752PaidBridge` says in its header that the earlier form (state is the history only) could not see earlier answers and that the tape form is the corrected one; a consumer must use the tape form.
- **F5** acceptance. The census acceptance (selected, with K) against `Accepted` (with K × T): see 1g. The retry weights of item 17 use the selected one throughout.

## Summary

Every name cited by rows 1, 2 and 17 exists on main. Clauses with no located declaration: starts,
words and clocks in item 1; stationarity and retention, damage and cost, key split and cutoff in
item 17.
