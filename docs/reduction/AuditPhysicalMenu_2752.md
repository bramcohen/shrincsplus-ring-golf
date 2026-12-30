# Audit of PhysicalMenu2752.md (worker 23)

Sources only. Note read at 638f5b2f3d on bramcohen/astra-w23-menu (276 lines; the copy at the branch tip 1bb36a3108 has grown to 389 lines and the added part was not read). Lean read at the tip: ReaderPartialProbe2752, ReaderMenuGrid2752, ReaderMenuChoice2752, PhysicalMenuEndpoints2752. No build was run. No sorry, axiom, admit or native_decide text in those four files.

## 0. Verdict

The counterexample is correct and agrees with the endpoint lemmas on the branch. The replacement, StableAt with a partial probe, does feed the eM binder: ReaderMenuGrid2752.partial_eM has exactly the eM inequality as its conclusion, and partial_average, on which it rests, is proved and I checked its argument by hand. What is not proved on the branch is the physical part: that the real probe is stable (the prefix induction) and the two sums linking M and Z to the box weights. Those are hypotheses of partial_eM and of Request.stable. partial_eM is not yet applied anywhere.

## 1. The counterexample

Claim: literal equality of physical traces under a change of one selected variable is false. Changing a selected quarter zero from 0 to 1 changes the first triple of its live slot, the degree-seven packet of the half that selected it, and, with capture digit zero, its saved mark.

Against PhysicalMenuEndpoints2752.lean:

- Follows q s hdr base nonce L: the degree-seven label is absorb of the header, pairTag base nonce, and the two triples loaded through x6 and x7; each lower label L n is absorb of the header, serial base n, and L (n+1).
- installed: after a completed fill with capture digit d ≤ 7, load t dest = L 0 and load t (dest+24) = L d. So the stored root at the slot is the slot's own degree-zero label, and the saved mark is L d. With d = 0 the mark is L 0 as well.
- Endpoints: leftRoot and rightRoot give each run's own root, and halfZero equates the two roots only when 20 ≤ slot. By the note's layout, slots below 20 are quarters and 20 and above are halves. So the Lean deliberately does not equate quarter roots across two runs, and Endpoints.half is stated for halves only.

Consequences, by these statements: a different quarter zero is a different L 0, so a different stored first triple, and a different mark when d = 0. A half's degree-seven input is the pair of triples loaded from its two operand pointers; when one of them is the changed quarter root, the packet differs. MATCHES the note. The counterexample therefore stands, and it is consistent with the remark that the original paired fill lemma, which needs equal roots, cannot be used for a changed quarter zero.

I did not verify in source that the half's x6 and x7 point at the quarter slots' first triples (the note's pointers at +48+4b). That is the one link taken from the note's prose.

## 2. The replacement

ReaderPartialProbe2752.lean:

- StableAt E r (16): for x in the box with r x = some (j, a), every y in the box that agrees with x off j has r y = some (j, a). Identical to the note's displayed definition.
- wins r x (20): r x = some (j, x j) for some j.
- partial_average (22): with every E i of size at most 24 and StableAt, the weight of winning points is at most the weight of points with r ≠ none, times ceiling. Identical to the note's display.

Proof body read (26 to 77) and the argument checked by hand. For a winning x with r x = (j, x j) and each allowed u at j, let y be x with coordinate j set to u. Then weight x · atom j u = weight y · atom j (x j) ≤ weight y · ceiling. The atoms at j sum to one over the allowed set, so weight x ≤ ceiling · Σ_u weight y_u. The map (x, u) ↦ y is injective because stability gives r y = (j, x j), from which j, x j, x and u are recovered. Each y has r y ≠ none. The empty case is handled separately, so no dummy coordinate is needed when D is empty. MATCHES the note's "Direct finite-sum transcription" step for step. The probe is partial, so a point with r = none is neither charged nor counted.

## 3. Feeding gridBounds_of_gates_pop.eM

- ReaderPopulation2752.gridBounds_of_gates_pop (294) has the binder eM at line 355: (∑ ω, ∑ a, ∑ s, M ω a s) ≤ readerGamma * ∑ ω, ∑ a, ∑ s, Z ω a s. The same binder appears at 98, 185, 270 in the sibling theorems.
- ReaderMenuGrid2752.partial_eM (14) concludes exactly that inequality. Its hypotheses: a family of contexts c with boxes E c, probes r c and nonnegative scales; small; stable (StableAt for each c); cover (the M sum is at most the scaled winning weight); charge (the scaled charged weight is at most the Z sum).
- It rewrites readerGamma as Probe.ceiling by rfl. readerGamma is readerM / (1 − 24·readerM) (ReaderPath2752 58) with readerM = ((2^64 + 130)/131 : ℕ)/2^185, and ceiling is m / (1 − 24·m) (Uniform2754TransportBottomDriverProbe 15) with m defined by the same expression (Uniform2754Menu 92). The two agree as written; the rfl is unbuilt here.

So the replacement feeds eM with the same constant readerGamma. No constant changes.

## 4. What is still a hypothesis

- ReaderMenuChoice2752: Request, graph, probe, probe_iff, hit (an MData.Hit on an active request gives a win of the probe), Same, transport, and stable (78). stable derives StableAt from prefixes: for x in the box, an active request and a hidden j, every y agreeing off j has a Same request (same ring, hidden predicate, kind, selections and exclusions). That is the conclusion of the note's "Prefix induction"; the induction itself is not in Lean.
- graph keeps the hidden check (u.hid u.es p.1), as the note requires against the unary branch of Account.selected.
- cover and charge of partial_eM, which carry the source marginal identification and the "tests at one step are disjoint and imply a charged middle step" claim.
- A search of src on the tip found no use of partial_eM or of Request.stable outside their own files.

## 5. Other points checked

- P(i) and its inverse: for i = w² + j, (w, j) if j < w else (j − w, w); inverse l² + r if l > r, else r² + r + l. Checked: the second case gives j = r + l with w = r. Caps (25, 616), (17, 274), (15, 211) agree with the enumeration I recomputed for NonceRisk2752.
- 46 variables per owner: 4 quarters × 8 degrees + 2 halves × 7 degrees = 46.
- E(j) of size at most 4 or 24: quarter indices are below 5 and half caps at most 25, less the variable itself.
- The fibre ratio m / (1 − 24m) is the ceiling of section 3.

## Not checked

- Build, axiom report, time and memory.
- The replay induction (the three-part relation and the four bullets) and the cylinder lemma. These are paper arguments; I located no Lean statement of the cylinder equivalence.
- "Exact weight" and the service sampling paragraph.
- The prefix induction steps 1 to 3 and the four arguments of Seed.middle (VarSel, FixedIn, ValOut, UniqueM).
- Ring.unique, MData.Hit, HitMid, Probe.Blind, Account.selected beyond their names.
- LocalRecord*, NonceCoverage2752 and the part of the note added after 638f5b2f3d.
