# R.12.3 — simultaneous fee optimum for fixed reply fields

Measured definitions at a26965a5ae in Uniform2752ReaderService,
ReaderFee, ReaderProposal, ReaderSeedBid, ReaderBill and
ReaderInstalledSuffixBill2752. Rate table in Uniform2752FinalPExtMeterRates.
All inequalities exact. This settles the action choice for the fee
component even before establishing replay.

Fix every field other than bid. For each tag b, initial slot and
grid observation use the actual suffix launches for cleanCore.
Let C be the number of suffix indices with snapshot some ask q
such that frame q = none and either q = padding or cached q es = none.
Use the enlarged history at the launch itself here. Missing snapshots
contribute zero. Let B be the requested lower bound in h_suffix_fee.

There exists a single family of actions satisfying **all** these
fee constraints iff B ≤ C * floorQ for every required copy.
The forward direction holds even for arbitrary bids. No coupling
of installed and posterior histories is needed for this equivalence.

Indeed changing the bid keeps Desk.panel by reduction. The channels,
tree, terminalCore and cleanCore and hence launches are unchanged.
For any balance, act outside C returns blank 11 or blank 0, both
fee zero. At a counted index it returns blank 6, a guarded bid,
or blank 0. The only multi-tick rows 12 and 13 both have zero fee,
as does row 11. For every remaining row k = 1 and actionTable2752_valid
bounds the fee by floorQ. An inactive bid zeros the fee and guarded
does not change it. This proves the upper bound by summing.
In particular borrowing balance at another key cannot improve it.

Conversely choose withActions on each desk with constant
Action.guard true none. Desk.priced gives Priced globally.
At padding the test precedes the cache branch and gives blank 6.
At an unframed nonpadding miss with Form, seedBid supplies silentBid
6. Otherwise the quote supplies row 7 active. Both rows cost one
tick so act accepts at every balance. Both have fee floorQ. The
sums therefore attain every bound simultaneously. The same proof
works for arbitrary row 7 active bids with priced targets, which
permits later mark choices. It uses no observation-dependent switch
between bids at the same key.

For the installed rowFee, #597 places every positive charge in the
installed analogue of C. Under response replay, map that index to
itself using the suffix identification of #608 and cached-presence
agreement on encoded histories. The four prepended reads only add
padding to the cache, which the act test treats separately. History
annotation preserves read keys and cannot turn an issue into a read.
Thus this action proves h_suffix_fee conditional on replay. More
generally only the displayed per-copy inequality is required. If it
fails even once no bid-only repair is possible with those responses.
Verification for the actual reply fields without replay, and simultaneous
coverage of any required mark, remain gaps.
