# Consecutive identical theorem parameters

Trade Hdr spends 0 μG, credits 0 s and targets 15000 B less
source with medium integration risk. This is restricted to the
same 2547 residual files as ReaderNames2752. Use only binder
text. No declaration-name bytes, comments, print lines or
spacing changes are charged to Hdr.

A concrete candidate in Alias29FieldFrame at cae8a714ff is the
run after mem0 beginning with mem1. Introduce the following
local declarations before the run and close the section at
its end.

```lean
section
variable (base : Word) (s : MachineState) (h5 : s.getReg .x5 = 4096#64)
include base s h5
```

Delete these three leading binders from each theorem in order.
Leave mem0 alone because it lacks h5. In particular the expanded
type of mem1 must still be

```lean
theorem mem1 (base : Word) (s : MachineState)
    (h5 : s.getReg .x5 = 4096#64) : Preserve s (st1 base s)
```

An unused proof parameter can disappear without include. Compare
the binder order, visibility, universe parameters, local instances
and actual theorem types after elaboration. Reject a run if any
statement changes or if its proof requires a different local
context. No general automatic equivalence of leading parameters
and section variables is assumed.

Run `python3 -I -B docs/reduction/scripts/ReaderHeaders2752.py sizes.tsv --rows`.
This lexical pass finds common prefixes of adjacent theorem
headers. It tolerates intervening axiom prints and retains them.
It counts the UTF-8 bytes of each binder after the spacing pass.
For r theorems sharing k binders of total length L, score
(r−1)L − k − 32 − I with I the byte allowance for names in
include. This pays for section, variable, include, end and
separators. For a prefix of the declarations, choose the better
of omitting its final theorem and adding a final run to the best
disjoint selection before that run. The longest matching prefix
is the one priced for each interval. A shorter prefix might be
better for some intervals and is not credited.

The scan gives 48700 B before exclusions. Its 410 residual runs
cover 1352 theorems and give 24788 B before a further 9788 B
holdback. The output digest with LF is
`f455e2bf014d031032031451b8d784564259e2d96b42d800584f31b6e952e002`.
The 24-theorem example gives 1197 B. The estimate is too small
to extrapolate as a large general saving on statements.
