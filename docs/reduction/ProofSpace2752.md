# Proof spacing inside seven structured families

| ID | Stage | Owner | Evidence | μG | B | CPU s |
|---|---|---|---|---:|---:|---:|
| PS | source estimate, high | astra-w20 | ProofSpace2752.py | 0 | −70000 | 0 credited |

The S screens in NonceSpacing2752 at 9a50903ef, SignerSpacing2752
at 7eb87f6e8 and NonceIndent2752 at c8cd36270 all exclude these
seven prefixes. Use only proof continuations, leaving statement
lines, names, scopes, imports and options alone. Skip ChainRadius
because of OW. Other structural rewrites can still remove some
of the candidate proof lines. Rerun on surviving modules before
adoption. No claim about supplier sources.

Run python3 -I -B docs/reduction/scripts/ProofSpace2752.py on the
projection folder. Match sizes at cae8a714ff after removing redirect
deltas. This is a length screen only. Skip comments, tabs and
quoted source as detailed in the script. Start after the line
containing the proof introducer. Remove spaces around selected
operators and after commas between simple token boundaries.

For indentation, freeze the leading columns of the statement
including the proof introducer. Visit the distinct positive
indentations in increasing order. At each unfrozen indentation
assign one more than the preceding assigned column, starting at
zero. This is at most the original column by induction. Therefore
each fixed column is still strictly greater than its predecessor
and all original comparisons between leading columns persist.
This does not control offsets inside a line, parsing of notation
or the scope of tactic sequences. Require parsing, statement and
axiom checks on the submission copy and revert failures.

| Family | Candidate B |
|---|---:|
| Alias29Contacts | 23747 |
| ChainRim | 8610 |
| High | 16222 |
| Ordinary | 31656 |
| Outside | 27494 |
| Transport | 16227 |
| Verif | 21347 |

2297 files change in memory, saving 145303 B before reserve.
Discarding the largest 500 entire file gains leaves 73944 B.
The 75303 B reserve covers both failed edits and overlap with
later structural cuts. SHA256 of each screened proof line with
module, NUL, candidate text and LF in tree order is
`1943f9a3fb9cd9bf2ed59fb8bef3667e9250f97e638f6fc2c5c7b9a579732fe6`.
