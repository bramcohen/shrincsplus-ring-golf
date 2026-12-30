# R1b check: higher-set congruences and common-request determinism of the lower tree calls

Row R1b of [LeanRemaining](LeanRemaining2752.md) asks for `UpperRow.enabled_hi`, `e_hi` and
`OwnerRow.t_hi`, `nb_F` for the four rows of [TopAssembly](TopAssembly2752.md) §R.2, built as in
[ReaderRowsLog](ReaderRowsLog2752.md) §4. This note checks which part of that row is real work.

## 1. The congruences are rewrites

ReaderRowsLog §4 defines every row through the selectors of §3: `rec_3 y` from `sel_3` on
`τ_3(y, 0)` and `y` restricted to `J_HT3`, then `rec_2`, `rec_1`, `rec_0` from the previous row's
`e` and the block of `y` at the previous row's address. Each congruence is then a rewrite by the
previous row's `e_hi` and `tau_fixed`, because every argument of `sel_l` is `y` read on a subset of
the row's `Hi` (`L.fixed ⊆ upperHiTop ⊆ upperHiSuffix ⊆ upperHiBranch ⊆ upperHiLeaf`, and the
previous row's block cells lie in the next `Hi`). `nb_F` is `congrArg (Sigma.mk p)` on the leaf
block. None of the four uses any property of the machine.

Determinism (ReaderRowsLog Lemma 3.3) is needed elsewhere: for `sel_l` to have at most one
matching cylinder, and for the success cylinders to be disjoint from `zeros` (`rec_keep` in R4/R5
and `issue` in R3).

## 2. Lemma 3.3 for the lower tree calls

The claim: two completed calls of tree `l ∈ {2,1,0}` with one active input `(a, tri, c)`, whose
examined maps agree on common requests, issue the same requests, return the same `x10` and, on
return 1, select the same root pair and child links. It is checked here in two parts.

### 2.1 The search

From the root seek after install, the machine follows the logical traversal `Traverse.succ l I h`
of the heap modules (`SignLogHeapSearchDet2752`), with `I = inputsOf l s`, the tree word at
`0xb2008` and the tip triples. The configuration sequence is a function of `(l, I, h)`, and `h`
enters only through the requests of each step: the tip packet, the second tip request at HT1 and
HT2 (a function of the first answer), and the pair request of a match. The record lists and
bucket buffers can hold stale data from earlier calls, but the search never reads it.
`Realizes` at the empty heap fixes the descriptors and the cleared bucket heads after install,
and every record read goes through the logical heap. So occupied slots of earlier visits do not
enter the search.

Lean (`SignLogHeapTwoHash2752`, no hypotheses beyond the agreement):

* `tip_answer_congr`, `step_congr`: hashes that agree on the requests both make at a
  configuration give the same requests and the same successor.
* `trail_add`, `queries_mem`: trails split at any step, and the requests of step `m < n` lie in
  `trail c n`.
* `two_hash`: two runs from one configuration, each stopped first at `nᵢ`, under hashes that
  agree on the common requests of the two traces, have `n₁ = n₂`, the same trace and the same end
  configuration.
* `Outcome.sync` (`SignLogHeapSearchDet2752`): at one end heap both ends miss, or both are root
  hits with the same `x17`, `x18`. The case is fixed by the heap (`RootHit` has `active = 1`, a
  miss has `active ≠ 1`).

### 2.2 The offer callback

After a root hit the call offers the pair to the judge at layer `l + 1`.
`Stores.UpperOffer.query (parent l) s` hashes six words. Word 0 is `S[4328 + 8·idx] << 12 | tag`
(the leaf header) and word 1 is `S[4320] >> shift` (the parent position), both fixed by `a`. Words
2–5 are the two records at `x17` and `x18`, heap memory written by this search and fixed by the end
heap. `Callback.Decision` reads the answer, `TARGET` at `0x18f0 = x2 + 32` and `PAD` at `0x18f8`.
`status` and `refusals` are functions of these alone (`drawn`, `Screened` and `decoded` depend only
on the answer and `TARGET`). Install sets the offer counter at `0xb2010`, and each resumed round
lowers it by one. A draw writes the decoded output, which the call never reads.

So the read set of one lower tree call is the one Lemma 3.3 lists: header words fixed by `a`,
`TARGET = c`, `PAD = 0` at entry, the fresh counter, the count banks, the tip triples and the heap
this call builds. The live-state claim is correct for the lower tree calls on the capped image.

## 3. Remaining work

* **Lean, lower calls.** Lift `two_hash` through the offer rounds. Per round, the heap, `PAD`
  and the counter at the next root seek are a function of `I`, the header words, `TARGET`, the
  previous `PAD` and counter, and the answers. That needs a logical round function with its link to
  `Offers.Search` / `Again` (`SignLogHeapSearchOffer2752`), then the two-state corollary: same
  rounds, same requests, same `x10`, same selected pair and child links.
* **Outside this note.** HT3 (`sel_3`) and the HT0 owner row (`exitOne`, the menu cache flags and
  the owner cache) are separate machine segments, covered by W8's rows.
