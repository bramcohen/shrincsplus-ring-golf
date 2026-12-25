# Map of the price-ledger obligations onto the notes

Status, 25 December: a second reader's map, made from that reader's own reproductions of the notes
(Cut, Carry, Padding, Witness, Onset, Release, Entrants; also Pins, History, Reset, Turn, FreeBlock,
TwoDays where named). No new run and no judgement of the mathematics. It covers items 3 to 6 of
[CandidateObligations.md](CandidateObligations.md): which note covers which clause, which clauses no
note covers, and where two notes assume different conventions for the same quantity.

A third reader, working alone with no referee imports (25 December), reproduced the Release grid total exactly (three 2,035,056,827,943,981; complete 46,549,166 ticks; pair 2,079.449572 μG) and the Turn plus Onset totals exactly (2,001.235455 and 2,150.003397 μG), and traced every differing cell between its own earlier evaluator and the referee's to four named rule differences. These are reproductions of the arithmetic; the totals stay conditional on the same hypotheses as the notes.

Each entry gives the clause, then the covering note, then what the note leaves conditional.


## Item 3: H1 projection

- **3a** restPrefix and sides onto actual window histories through j = 26, 27: NO NOTE. The replays price cells up to j = 27 (Onset changes exactly j 18 to 27, Release j 9 to 27, Entrants j 13 to 27) but none states or proves a projection; nothing treats 26 and 27 separately.
- **3b** aliases of length 11 or more: Cut section 1 (geometry enumerated, 24572 pins: after its cut an off-centre owner supplies only C or H at r+1, a send and not a visit) and Release section 2 (the centred owner at lag eleven departs, unique completion). Both are per owner; neither is a statement about the projected history. Outside the seven: History (rates 1/1023 and 1/511 at lag 11 or more).
- **3c** reused pins kept joint: none of the seven. Pins section 1 (regrouping identity, joint fibres) and section 3 (reuse table, alias(y)/1024) are the only place; Pins itself says the inner law must still use the full joint fibres.
- **3d** right-edge branches conditional on the target: none of the seven. Pins sections 4 and 5 give the table averaged over the target suffix and say that for an actual fixed suffix the table tests apply, not the averages; the Mixture replay prices a per-slice maximum (457 rationals, no tick). So the conditional form is priced but not stated as a lemma.

## Item 4: pinned block charge, clause by clause of the displayed statement

- **4a** left experiment (marked owners conditional on their occupied sites, reused owners jointly, zero fibres zero): none of the seven; Pins section 1 only.
- **4b** G_b retains every pending obligation opened earlier: NO NOTE. Carry section 6, Witness section 5, Cut (exclusions), Release, Entrants and Onset each exclude pending tests in so many words.
- **4c** every positive entry-history slice H, clipped count c, v nonnegative and increasing: the v hypothesis is common to all seven (Padding tail nondecreasing; Release section 3; Onset; Carry and Witness test every threshold step function, 0 to n+2). The slice is not: Carry, Witness, FreeBlock, TwoDays hold for aligned, fully active, unpinned blocks with no entry conditioning; Release (a) and (d) and Entrants section 1 assume the word and assignment laws on the entry slice and do not prove them; Cut holds on clean histories only.
- **4d** exitChecks on refined slices, measurability on each next exit cell: NO NOTE. Witness section 1 has the continuation hypothesis (remaining payoff at most v(N+1) on each history retaining the named tests) as an assumption; no script touches it.
- **4e** right side is the uniform unpinned population on the slot history, Slots at c: Padding (slot counts 65960, residual 35930, overflow 3550, coupling 24576 atoms; table and payment match BellmanTable 26-33 and MultiPayout 14-20). Not covered there: that the engine numbers are that ideal price .
- **4f** the mixture with rho inside the target mix (lambda_l, rho_l(targetKey, a)): NO NOTE among the seven states a lemma with rho. Padding has no target key. Witness section 3 and FreeBlock use fixed profile mixtures (17/32, at least 5/9) on the physical side, which is a different mixture. The Mixture replay takes a maximum over three mixtures per slice, not a convex combination.
- **4g** priced rows, ordinary plus each single warm day shifted by 2: Carry section 1 (warm terms at v(M+2), 2369441600 thresholds) and Witness (same right side); Padding has one sentence on single warm payments; the engine row already has the shift .
- **4h** paid masks include zeroing the forbidden day; forbidden rows without monotonicity: NO NOTE. Every one of the seven excludes the forbidden block or day (Padding touches only phase None blocks).
- **4i** overflow rows: Padding (row 16, 3550 overflow cases, 340 with fifteen) and the Release and Entrants replays use it exactly as stated there.
- **4j** lambda and kernels fixed in advance, not fitted to G: true of what was read (profiles and rate lists depend on k, n, j, the day mask and the target turn pattern only), with one thing to state: the Mixture maximum is chosen per slice by whether the right endpoint is reused, which is a function of the pins, not of G.

## Item 5: boundary rates

- **5a** gap 4, log-preserving partition at the last observation: none of the seven proves it. History has the counting proof (the integer sweep and the maxima were reproduced, not the partition claim, which is argued). Cut section 2 and Entrants consume the rates through Reset (2^k p_d, k at most 2; 1/1024 and 1/128).
- **5b** gap 5, fresh left suffix and the fixed-target synthetic outcome a = 2^(i0-10): NO NOTE among the seven and no file under docs/reduction other than the obligations page mentions the synthetic outcome (searched for the word); it exists as code in the referee replay  and in a relay description. The nearest notes are Carry and Witness, which treat the last-day pair of a free block, a different statement (unpinned, one more centre).
- **5c** whether neighbouring witnesses refine either history: stated as an open condition in four places and settled in none. Witness section 5 (a selected owner still carries a site observation), Carry section 6 (conditioning on which owners supplied a pair reveals information on the others), Cut (previously disclosed sites and incoming tests excluded), Reset (testing the failure of other candidate witnesses first needs a separate argument). The page's own example (k = 0, n = 4, j = 21) is consistent with these.

## Item 6: H3 to H5

- **6a** joint multi-hit cones: Entrants section 4 (joint loss; an independent enumeration of all 195 cases agrees, joint never above the product), Witness (ordered sum over owner pairs, counted with multiplicity) and Carry (one extra centre for the last pair). All three are inside one block; none is a cone across blocks.
- **6b** class and tail closure: Entrants takes the maximum over classes of equal unpaid digits; Padding clips the tail at 16. Closure under the continuation is not shown by either.
- **6c** merged roots: NO NOTE.
- **6d** departed-helper re-pins: Release (departure at lag eleven, owner then ignored for the rest of the block, failures discarded), Cut (what it can still supply), Carry section 5 (1532 cold returns at h = 9, deferred to Reset), Reset (1/512 at age nine, attained). A second pin on the departed owner is Pins section 3 only.
- **6e** multiplicative day fees with the warm shift: Padding section 1 (product over days, fees in [0,1] fixed) and Carry (shift 2); Onset adds three payments on block 1.

## Where two notes use different conventions for the same quantity

- **C1** fee load. Carry section 1 and Witness prove the comparison with fees at the number of owners present, n (Carry: n+1 in the two-day case q = 2, 3 with only the last day required, which a variant run showed is necessary). Carry section 4 and Onset say fees at the original q. Padding, and the Release and Entrants replays, keep the fees of the original load on a table with q minus removed helpers. These agree only if fees are nondecreasing in the load and the comparison is available at the smaller load; no note says so.
- **C2** the count on the left. FreeBlock: v(N). Carry: v(N + A), A the indicator that both alternates are occupied. Witness: the sum over ordered owner pairs (count c times h). Witness fails at two days where Carry holds (the two-day counterexample, reproduced with independent code). A ledger row has to say which of the three it charges.
- **C3** the warm term on the right. FreeBlock: v(M), with v(M+2) allowed as an option (its line 44). Carry, Witness, the obligations page and the engine rows: v(M+2). The 2,369,441,600 carry thresholds are for M+2 only.
- **C4** rank loss. Release: maximum over all later target digits. Entrants: over the unpaid digits only (221 cells go down for that reason). The free-block comparisons (Carry, Witness) are per fixed target turn pattern (4 or 8 masks) and carry no such maximum.
- **C5** the target. Obligations statement: uniform target, bound conditional on H; boundary repairs: a fixed target path. Free-block notes: per fixed turn pattern. Entrants: mean over target words inside a maximum over classes. Release: maximum over suffixes. Pins section 4: averaged over the suffix.
- **C6** assignment of heads to helpers. The statement fixes an assignment (reused owners identified); Pins section 1 fixes labels and pays the union factor; Release (d) and Entrants need the assignment deferred and uniform on the remaining labels. Fixed and deferred are not the same experiment.
- **C7** site mass of one owner. 1/2048 per active day in Padding and the abstract table; 1/1024 unpinned, 1/1023 and 1/511 at lag 11 or more, 1/511 and 1/255 at lag 10 (History, the page); 1/512 after a C disclosure and 1/128 for a cold partner (Reset, Entrants); 2A with 8A^2 at most 1/(255 x 511) in Cut; denominators 2048 - 2^(4+h) in Onset (1/1984 in Witness section 4). Each is for a differently conditioned owner; the notes do not carry a common name for the conditioning, so the ledger must record the history class per row.
- **C8** one premium, two derivations. Cut section 3 and Turn section 1 both arrive at b(q-1)/(255 x 511) with the same exception; it is not said whether they pay for the same pairs . The allowance 3Am/2 + b(1/511 - 3A/2) of Cut section 4 is still NOT LOCATED elsewhere.
- **C9** load range. Default FreeBlock and TwoDays: up to 28. Carry and Witness modes: up to 29. The Book bucket is 5 to 29 with a launched carrier .
- **C10** block scope. Carry, Witness, FreeBlock: aligned unpinned middle blocks. Onset: block 1, unpinned. Release: full prefix blocks with a + 3 < j and owners on centre at entry. Entrants: later entrants in the same blocks. Cut: after the cut. None covers the forbidden block, the block containing j, or the suffix.

## Summary

Covered by a reproduced note, conditionally: 4c (v only), 4e, 4g, 4i, 6a, 6d, 6e. Covered only outside the seven: 3c, 3d, 4a, 5a. No note: 3a, 4b, 4d, 4f, 4h, 5b, 6c. Source: the reader's own reproduction reports on the notes; the notes were not reread for this map, so a clause added to a note since it was read would be missing here.

