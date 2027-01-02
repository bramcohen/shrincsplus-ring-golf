# Local opens and token boundaries in the certificate packer

A local open applies to the following command. When every
namespace in `open Ghost in` is unused, deleting only Ghost
leaves an invalid command. The shaker now removes the prefix
when it has no targets and retains the final `in` whenever at
least one target survives. It never treats that keyword as an
additional namespace in a plain local open.

The minifier can also change how Lean reads an expression.
For example, `0≤s` uses the signed comparison token and
`0≤if` starts with `≤i`. The pinned parser rejects both as
substitutes for `0 ≤ s` and `0 ≤ if …`. The minifier keeps a
separator where the next token could extend the operator.
For longer tokens the next character alone is insufficient.
For example, `→A[` and `=o[` need protection when a bracket
immediately follows the identifier, while `→Set` and `=out`
can stay tight. The replay exercises both cases.

A second regression concerns layout. In a record starting
with `{ left := n`, the next field can start directly under
`left`. Compressing every indentation level into a single
space moves that next field to the left. For blocks with an
unclosed brace and an assignment on the same line, R1 now
shifts indented lines by a common amount, as it already does
for tactic bullets. The examples cover both record literals
and updates. This protects relative indentation. Changes in
the width of text before a field, for example when renaming a
variable before `with`, can still affect alignment.

To identify reserved short names, inspect the values of
`Lean.Parser.getTokenTable` after importing Mathlib and
ShrincsGolf in Lean 4.33.1. Of the ASCII identifiers of two
or three characters absent from the existing keyword list,
the measured additional tokens are GL, bif, mut and to.
In particular, Lean rejects a namespace named GL in a file
importing Mathlib. Both short-name generators now skip these
tokens.

Run the regression and its generated Lean examples from the
repository root with the pinned toolchain and Mathlib on LEAN_PATH.

```sh
python3 -IB tools/replay_notes.py pack_syntax_2752
python3 -IB docs/reduction/scripts/pack_syntax_2752.py | lean --stdin
```

The replay checks the transformed source and deterministic
output. The second command checks that Lean accepts the examples.
Neither establishes that every packing transformation preserves
elaboration or that the certificate fits the venue gates.
