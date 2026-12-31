# Names and spacing in the retained supplier source

| ID | Stage | Owner | Evidence | μG | B | CPU s |
|---|---|---|---|---:|---:|---:|
| WN | source estimate, high risk | astra-w20 | WalkUnion2752.py --tickets WN | 0 | −30000 | 0 |
| WSpace | source estimate, high risk | astra-w20 | WalkUnion2752.py --tickets spaces | 0 | −70000 | 0 |

Both apply to the post-LT 6.1 sensitivity only, outside S. They
reduce the 2260421 B scenario to 2160421 B, still 342047 B above
the 1818374 B inventory. Leave WS5 excluded. Recount on any new
redesign of the retained source. Neither changes the checks.

Run WalkUnion2752.py with the ledger folder and --tickets. The
scan uses 593 nonempty sources. Skip the mixed edits, all
TraceSlice files, TraceLight, imports, scope and option commands,
standalone comment blocks, lines with strings or escapes and files
with remaining block comment delimiters. Preserve axiom reports,
renaming their targets along with the declarations.

WN finds 2879 lowercase-initial names of length at least six with
exactly one selected declaration each. Use fresh four-byte names
in a dedicated range (one letter followed by three base-36 digits).
Count 17065 B on declarations alone or 80390 B including lexical
matches. Cap at four occurrences per name including declaration
to get 52020 B. The 22020 B reserve covers false matches, public
interfaces, automatically generated names and collisions. Require
resolution by full declaration name before rewriting, including
references in excluded files, with no credit there.

WSpace counts 39175 B halving indentation (round up), 6939 B blank
lines, 5029 B after commas, 15959 B before colons, 10574 B around
assignments and 32630 B around selected binary symbols. Treat
110306 B as a search budget. Preserve indentation comparisons at
line breaks, token boundaries and parsed application structure.
In particular skip any subtraction, unary sign or precedence
ambiguity and retain required spaces around tactic syntax. Revert
unsafe edits within 40306 B. Compare exported types and proof
dependencies after mapping names back, and queue verification of
all changed files and their callers. No timing change credited.
