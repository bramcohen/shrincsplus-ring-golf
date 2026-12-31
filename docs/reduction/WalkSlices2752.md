# One certificate per warm sheet

| ID | Stage | Owner | Evidence | μG | B saved | CPU s |
|---|---|---|---|---:|---:|---:|
| WS | paper, high risk | astra-w20 | WalkSlices2752.py 16/8 | 0 | 20000 S | 0 |
| WS4 | paper, high risk | astra-w20 | remaining four families | 0 | 140000 supplier only | 0 |

Price WS only if retaining the 16/8 cube. OW reserves that cube,
and ShiftLightCube uses it. WS4 reduces a future supplier price.
Keep these estimates separate from the flight and prefix cuts.

## Invariant

In WarmCore let V be the original row expression at q,n. Build
the sheet by the original nested put operations, inlining V into
each put. Let T k contain rows 0 through k−1 with the zero default.
The invariant for fixed family F and load q is

```lean
allBefore (fun n row => rowOK F q n row = true) k (T k)
```

At zero apply nilOK. For the step T (k+1) is definitionally
put k V (T k). Apply addOK to the proof of rowOK F q k V = true
and the induction hypothesis. On argument n=k this reads V.
On n<k the new put leaves the previous row unchanged. At k=q+1
this is layerOK F q sheet. Keep the same public sheet and bounds
names in the same namespaces so that the existing cube assembly,
including downstream references to sheets below ten, stays intact.
No reassociation of the rate arithmetic is involved.

In the body of bounds unfold layerOK and sheet. Refine the nested
addOK applications from q down to zero with a placeholder for
each current proof and nilOK at the end. The remaining goals are
the individual closed row predicates. On 16/1 and 32/1 apply
flatRow with the corresponding a and b flatness proofs to the
constant row. Check the one remaining Boolean by kernel decision.
On 64/1, 16/7 and 16/8 directly check the original row predicate.
Preserve all 435 decisions per family. Recheck maximum q first.
In case of excessive heartbeats split the same induction at
fixed intermediate k and keep the shared sheet tails named.

## Accounting

Run python3 -I -B docs/reduction/scripts/WalkSlices2752.py.
The sorted-by-loop records of name, test count, cell bytes and
fixed bytes have SHA256
`234abcb3b6136bdf7632902d72ba6f6993c77c19434967e2f8eeecab7b556818`.
All 145 source sheets match the row templates at 339386afd.
Exclude existing imports, options, namespace and print lines
from the old price. Include the new namespace and print lines.

| Width/band | Old body | Proposed | Difference |
|---|---:|---:|---:|
| 16/1 | 81101 | 30310 | 50791 |
| 32/1 | 81101 | 30310 | 50791 |
| 64/1 | 58211 | 24133 | 34078 |
| 16/7 | 58269 | 24162 | 34107 |
| 16/8 | 57573 | 23814 | 33759 |

The 16/8 old price agrees with SourceStructure excluding setup.
Reserve 13759 B there and 29767 B on the four suppliers for splits,
normalization or overlap. No launch reduction is assumed.

This pricing preserves the literal proposals already present in
TraceQuote and the book input of TraceGenerate. It introduces no
elaborator. A separate delivery change to those producers requires
repricing. An ordinary-term alternative for the proposals uses
Proposal.estimate on the exact same arguments for each constant
and Proposal.fromList of the estimates for t in range (n+1) for
each variable row. This retains the default zero at t>n. It may
force large kernel recomputation, so no timing or size benefit
for that variant is claimed. The proof obligation remains the same
closed Boolean even if a proposal producer changes.
