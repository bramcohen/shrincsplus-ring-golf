# Default proof arguments in repeated arithmetic side conditions

Use two shared ordinary declarations with Lean's existing default
tactic arguments. The proposed statements are

~~~lean
theorem o7 (p : Prop) (h : p := by omega) : p := h
theorem d7 (p : Prop) (h : p := by decide) : p := h
#print axioms o7
#print axioms d7
~~~

For an application with expected type P, try replacing (by omega)
by (o7 _) and (by decide) by (d7 _). The expected proposition must
determine the explicit placeholder before the default proof runs.
The tactic is still needed at the call site. The two theorems
simply return their proof arguments. For any P and h : P the
wrapper has type P and its output equals h by proof irrelevance.
This preserves even a later dependent argument indexed by that
proof, by substitution. No new syntax or tactic is needed.

The lexical count cannot check expected types. In particular a
placeholder whose only constraint comes from a later argument
may remain unsolved. Keep original terms for these cases, shadowed
names, inaccessible helpers, tactic failures and slow regressions.
Use a common predecessor already in scope and verify standard
axioms for both helpers. Try SignLogBootTips2752 and Alias29Sections
as stress tests before any large change. There is no Lean result yet.

Run `python3 -I -B docs/reduction/scripts/ReaderDefaultProof2752.py SIZES OVERLAY BLOBS BYPASS`
using the S sizes.tsv from ReaderLoadCut2752, the SignerBoundary2752
overlay with tab-separated owner and four records at 90c049b9e,
their Git blobs by ID, and SignerBypass2752.txt at 090ff7f46.
The signer count uses the 2019 surviving files. The S screen
matches 8420 files of which 8379 agree in length. Exclude the
FinalPProduct, Load, PairedLow, RimArithmetic and Alias29Diff
prefixes listed in the script. Ignore comments, strings and
diagnostic lines with a lexical filter. Count only parenthesized
single-tactic terms, saving 4 and 5 bytes inside parentheses.
The mandatory space between the tactic introducer and its name
becomes the space before the placeholder. Count no adjacent spaces.

| Census | Scope | omega | decide | gross B | after omitting top 250 files | target B | extra CPU s |
|---|---|---|---|---|---|---|---|
| W21.57 | signer | 7871 | 10127 | 82119 | 38516 | 25000 | 18 |
| W21.58 | S | 7693 | 8881 | 75177 | 36347 | 22000 | 17 |

The two targets hold back 13516 and 14347 B after the file
exclusions for helpers, failed sites and overlap with other
proof reductions. Reprice on the final surviving occurrences.
The timing sensitivity charges 1 ms extra per attempted site on
the full counts, rounded up separately. Both are high risk at
zero μG. Check elaboration, replay and peak memory in the queue.
