# CopyHigh across the projected closure

Use the S graph from ResourceLedger2752 at e70536932. Run
[scripts/NonceVerifierCone2752.py](scripts/NonceVerifierCone2752.py)
with isolated Python and the S directory as its argument. It checks
both input digests and reads no Lean environment. The report SHA256
is `759cc202d30ae21c639b0659d57266f1b55f0688152c973b1e8d802b92f2b92e`.

## One dependency change

Of 216 Verifier-prefixed modules totaling 908809 B, 174 totaling
734250 B depend transitively on Alias29PortProb. After the proposed
replacement of SignHistoryBitmapUpdate by Alias29Rv at VerifierCopyHigh
in NonceVerifierTime at d8c23abb6, zero of the 216 reach that module.
Alias29Rv already lies below VerifierImage2752. The only other file
losing that path is Assembly2752Limits. The sole remaining caller
of that affected region from outside it is SecurityClose2752.
Ensure the small memory lemma is moved with its helper and the
remaining uses do not need undeclared transitive dependencies.
The presence of another external route to Mathlib must be checked
separately.

The local union reachable from these 216 loses 79 files totaling
610716 B. The union from both security roots loses **zero** files.
SignHistoryBitmapSteps still needs SignHistoryBitmapUpdate.
In particular removing this dependency cannot pay a source deficit
by crediting those 610716 B.

## Larger groups without cycles

The projected graph has seven outside modules which both consume
and are consumed transitively by Verifier modules. They are
DivideBody, DivideLoop, DivideRun, ExtractRun, Wire2752HighStride,
Wire2752Read and Wire2752Sig. A single group crossing all seven
would create a cycle. Define the level of each vertex as the
maximum number of those seven encountered strictly after that
vertex on any path towards prerequisites. Thus every edge weakly
decreases level and entering one of the seven strictly decreases
it. A path leaving the Verifier set and returning to it must
strictly decrease level. At each level group consecutive Verifier
vertices by increasing cardinality of dependency closure with
name tie-break. Within the level every internal edge goes to an
earlier vertex. Hence contraction preserves acyclicity.

For a more limited pilot group just the 174 affected names, leaving
the other 42 separate. An unaffected module in the original graph
cannot import an affected one, or it too would reach Alias29PortProb.
The new edge leads to an existing prerequisite. Thus paths between
affected names still cannot run through the other 42. The same
level proof applies. The four nonempty levels contain 46,26,54,48
affected names.

## Direction and sensitivity

Use spend at zero for the neutral flags below, including the earlier
V and 5.10.2.3 flags. No reversal generates μG. All estimates use
zero source credit and are unmeasured CPU scenarios on S. Replace
the corresponding H scenario when using these. Do not add the
alternatives, or combine with a bundling change that already
removed the launches.

| Flag | Direction | μG | Saved CPU s | Largest original source group B |
|---|---|---:|---:|---:|
| CopyHigh on 174 unbatched | spend | 0 | 258.01 | unchanged grouping |
| At most 9 files per group, 21 groups | spend | 0 | 881.28 | 51112 |
| At most 18 files per group, 11 groups | spend | 0 | 938.88 | 93875 |
| At most 27 files per group, 7 groups | spend | 0 | 961.92 | 130992 |

The import row scales 120.11 by 174/81. Batching scales 5.76
by the number of launches removed. For the first batching pilot
the remaining linear import opportunity is 120.11 times 21/81,
or 31.14 CPU seconds. The 93 additional affected files have
no matched measurement in H. This extrapolates the cost for
a common dependency, with no claim about a changed kernel or
the final verifier. Price and source credit remain zero even if
the timing estimate fails.
