# Removing unused proofs from the two-root submission

Run scripts/ReaderLeaf2752.py from the repository root with
the ResourceLedger2752 projection directory as argument. The
report is a list of candidates for review. It makes no edits.

## Proof criterion

Use an elaborated declaration graph. Draw an arrow from each
declaration to every constant mentioned in its type or value.
Include opaque theorem proof terms, generated declarations and
any inductive or recursive group as a unit. Keep every root,
requested audit surface, supporting instance, registration,
attribute, notation, tactic extension and any other declaration
with an environment effect. Treat a required axiom report as a
use. Restrict deletion to ordinary proofs outside this keep set.

Delete a batch of proofs with no incoming arrows from the
current graph. Every remaining type and value still refers only
to earlier constants with the same declarations in the reduced
environment. In declaration order the same typing derivations
then check, since every constant lookup and definitional
unfolding in a retained derivation is unchanged. Repeat by
induction on batches. Each step removes at least one proof, so
the process terminates. This preserves the retained proof terms
and their axiom dependencies. Re-elaboration from source also
requires checking tactic search, local syntax and generated names.
Run the final source replay and compare required statements and
axioms. If a proof fails review, restore its dependency closure.

For instance HT3LaunchPair2752 at cae8a714ff proves Loaded.at_match,
then keygen_first_pair and signer_first_pair independently using
it. Both latter names have only their declarations and prints
in the scan. Keeping Loaded.at_match permits its direct clients
to continue using the matched pair. Another example is TrioSupport,
where deleting supportCount removes an explicit use of recover48.
Keep both if the support bound is itself a required deliverable.
No opportunity here depends on replacing any hypothesis.

## Screen and estimate

I counted occurrences over 26246 distinct src Lean blobs at
cae8a714ff, 315d20a4c and 6263f64d0, including non-S modules.
Only simple individual axiom print lines are ignored. Candidates
come from 2077 modules selected by adjusted S length, family
and name exclusions. Require a single occurrence of the proof
name and remove the tokens of its text before the next round.
The successive batch counts are 220, 25, 8, 6 and 2.
SHA256 of the ordered report records with LF terminators is
20e06ef0a6ce2b4ae4df0fe9acbcf3ed6cd38392180c40aa2869bb8965e22cec.

These 261 candidates occupy 106106 B before other cuts.
Deleting all whitespace from the estimate and charging just
four bytes for every long ASCII name in these proofs leaves
65498 B. Reserve 40498 B of that for false positives, required
prints, overlapping proposals and missing source. In particular
the three trees do not include all recovered or replacement
modules. Lexical counts cannot establish the declaration graph.
Check the precise current roots and all physical suppliers before
taking credit. Do not count the removed print commands here.

| Scope | Direction | Δ μG | Δ CPU s | Δ B | Risk |
|---|---|---:|---:|---:|---|
| S proof leaves | buy space | 0 | 0 | −25000 | high |

Keep every module launch and charge the full original time until
measured. MorePairs and ColumnsTBoundsCells are excluded. Deduct
any overlapping proof leaves from future whole-family cuts.
