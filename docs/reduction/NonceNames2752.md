# Short internal declaration names in the submission

Trade ND saves **47576 B** conditionally in the residual S source
with 0 μG and no checking seconds credited. High integration risk.
This is incremental to the spacing and common command estimates of
GateVerdict at 20a84eb08. All #print axioms commands stay in place.
There is no assumed speedup for shorter strings. The 47576 B could
instead fund one 32 KiB lookup table with 14808 B left for its
equivalence proof and calls, if timing establishes an advantage.

## Measurement

Run `python3 -I -B docs/reduction/scripts/NonceNames2752.py PROJECTION`
on the same frozen S inputs as NonceSpacing. Of 7145 base files
passing the byte length screen, restrict both declaration and usage
to the residual 2565 after the exclusions of GateVerdict, including
the extended signer, trim and ledger exclusions. No scope, option,
open line, import, comment block or whitespace saving is counted.
Skip unmatched block delimiters, lines with quotation markers and
declaration spellings that appear in a sample of binder positions.
Keep only ASCII final components of length at least six recognized
as declarations exactly once in the screened code, avoiding known
namespace components and selected public names.

Allocate globally distinct labels beginning with z followed by
one, two or three letters or digits. Skip any label already present
as a token. Give shortest labels to the largest capped occurrence
counts, breaking ties deterministically. For fixed eligible names
this minimizes the charged length under that count. Exchanging
two labels of lengths a<b on counts x<y saves (b−a)(y−x).
Cap each count at twelve body occurrences including the header
plus one print reference. Only credit body occurrences in the
declaring file and its print reference in the residual scenario.

| Counted spelling bytes saved | Full screen | Residual |
|---|---:|---:|
| Declaration components | 120396 | 40743 |
| Same-file print references | 42030 | 14254 |
| Other same-file occurrences, capped | 125450 | 40156 |
| Same-file subtotal | 287876 | 95153 |
| Other files up to the same cap, excluded | 164034 | 40297 |

The two columns use separate dictionaries. Never add them. The
residual dictionary has 6123 entries. Its sorted allocation trace
in script order hashes to
4eb80ebc55bc6d7a1910df7fdaed253a52828eeb9d7aa380257a48067c029f4b.
Reserve half the same-file subtotal rounded up for public interfaces,
ambiguous names, generated names, syntax and changes in the package.

## Implementation obligations

Use the readable original sources in development. On the final
submission select internal declarations by fully resolved name and
check the renaming on **all** consumers, including outside the
priced set. Textual uniqueness is insufficient. For instance
`mem_append` can name an unrelated library lemma. Keep external
root interfaces, name-dependent tactics, reflection and public
exported certificates fixed. Drop candidates whose generated names,
attributes or external references cannot be tracked. Update axiom
reports by the same map. Do not rename local binders for this trade.

For an accepted candidate require a bijection on declarations
including generated auxiliaries. Transport constants in types and
values through this bijection and compare expressions with the
originals, preserving universes and checking attribute visibility.
The reason this preserves proofs is induction on a typing derivation.
In the constant case use the transported environment entry with
the same universe substitution. The other rules commute with
renaming because substitution of bound variables is unchanged,
and reduction of a named body uses the transported definition.
Require unchanged imported constants and an identical theorem at
the closed root after transport. Check the emitted copy and replay
through the queue. The script estimates bytes only and makes no
edits or assertion of elaboration success.
