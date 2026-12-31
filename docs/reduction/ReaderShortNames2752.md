# Internal declaration names in the residual S source

A size pilot for the submission copy only. Retain the audited
development and a reversible name map outside that copy. This
is a lexical opportunity estimate with no Lean edits or build.

## Reproduction

Take ResourceLedger2752's S sizes.tsv, digest
430bf47e3e789fffa19e2c315da9b6a3e0c020190e531a96d465ed75f369cf13.
Subtract the sum of each caller's import deltas from redirects.tsv.
For each name take the first src blob matching name and adjusted
length from cae8a714ff, 315d20a4c, 6263f64d0 in that order.
This yields 8399 modules and 51022448 bytes before redirects.
Length matching cannot detect every changed blob. The estimate
does not count the 296 remaining modules.

Use the following Python patterns, with re.search on the module
name for the exclusion. Remove block comments non-greedily, then
line comments and the listed commands. This intentionally removes
the leading namespace, open and option lines already subject to
separate targets. Count only the identifier characters, never
spacing. This simple scan is unsuitable as a source transformer.

~~~python
exclude = r'FinalP|Product|RimArithmetic|Ordinary|PairedLow|Outside|Transport|ChainRadius|Alias29Contacts|High|Verif|Load|Alias29Check|ChainRim|Alias29Eval|Alias29Cached|Image|Nonce|Sign|Salt|Interior|ShrinkTrim|Ledger|Remaining|Limit|Security'

def strip(s):
    s = re.sub(r'(?s)/-.*?-/', '', s)
    return re.sub(r'(?m)--[^\n]*|^(?:import|namespace|open|end|set_option|#print|export) [^\n]*', '', s)

decl = re.compile(r'^(?:(?:private|protected|noncomputable) )*(theorem|lemma|def|abbrev) ([A-Za-z][A-Za-z_0-9]{6,})(?=[ :({\n])', re.M)
token = re.compile(r"(?<![\w'])\b[A-Za-z][A-Za-z_0-9]{6,}\b(?!')")
~~~

Count the second capture of decl across all stripped modules.
Take only names occurring as such a declaration exactly once,
in one of the 2615 nonexcluded modules. Count matching tokens in
those 2615 stripped bodies, including each declaration itself.
For each identifier of length L and count n use (L−4)n, or
(L−4)min(n,20) in the capped column.

| Kind | Names | Gross B | Declaration sites only B | Capped B |
|---|---:|---:|---:|---:|
| theorem | 6059 | 140393 | 42012 | 120369 |
| lemma | 94 | 2355 | 425 | 2152 |
| def | 1866 | 118200 | 10125 | 81008 |
| abbrev | 76 | 4067 | 371 | 3125 |
| Total | 8095 | 265015 | 52933 | 206654 |

A separate scan allowing uniqueness within the residual set alone
gives 286812 B under plain word boundaries. Do not add that figure.
For scale, the additional 1238 historical signer and reader files
outside S have 557720 B of open lines, 129453 B of set_option,
79523 B of namespace and 70911 B of end lines. These raw amounts
precede supplier omissions and header sharing. They are excluded
from this trade.

## Proposed transformation and check

First restrict to internal simple theorem and lemma names with
explicit declarations and resolved uses. Try four-character ASCII
names with a fixed initial capital and three base-62 characters.
Skip all names already present in the final source, dependencies,
reserved syntax, local scopes and generated names. Use a different
fresh spelling for every retained candidate. Exempt externally
required declarations, attributes referring to names, syntax and
macro implementations, name-sensitive automation, projections
and references without a unique source span. Keep any name whose
uses cannot all be located. Include qualified uses and axiom
prints in the actual rewrite even though prints have no credit.

For an ordinary explicit proof term, declaration-order induction
justifies this substitution. The new environment contains the
renamed earlier constants with their renamed types and bodies.
Substituting their names in the next type and term preserves
typing by the constant rule and induction over expression
constructors. The new constant name is fresh. This reasoning is
about resolved expressions. Re-elaboration of source can change
resolution or tactic results. Require the elaborated expressions
to match after inverse renaming and private-name alignment, or
drop the candidate. Recheck consumer builds, exported root types,
axioms and replay in the final package.

## Trade

| Scope | Direction | Δ μG | Δ CPU s | Δ B | Risk |
|---|---|---:|---:|---:|---|
| Residual S declarations | spend | 0 | 0 modeled | −100000 | high |

This reserves over half the capped estimate for ambiguous tokens,
existing cuts and implementation losses. No adjustment to the
gate balance until actual surviving occurrences are available.
If confined to theorems and lemmas only, use −60000 B instead.
These alternatives buy source room for a faster checker without
assuming any speedup from spelling changes.
