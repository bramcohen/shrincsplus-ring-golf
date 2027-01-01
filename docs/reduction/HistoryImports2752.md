# High source and history imports

Start from [FoldImports](FoldImports2752.md). Use HighSource on
3be20c474 and OrdinaryHistory and OutsideTriple on 07cc29e1e5.
These stacks already supply the receipt books and the outside tables
respectively. Carry the two encoded book redirects in OrbitArchive
and RollingShortEnd and the stored exception redirect in ExceptionBind
through the expansion. The names of the old targets are absent from
the planned reachable inventory. Each new target already occurs
there. The three changes therefore preserve its set of modules.

For each group in order, let D be the indicated set in the replay.
Leave these files in place. Change only direct imports in surviving
clients. Replace each edge into D by edges to every first vertex
outside D reachable through that edge, omitting duplicates.
Induct on the height in the import order. At height zero an interior
vertex contributes no surviving endpoint. At positive height each
successor outside D contributes itself and each successor in D
contributes its endpoints by induction. This describes exactly all
segments with surviving endpoints and interiors in D. Contract each
such segment on a path from a root, or expand each new edge to its
witness segment. The reachable vertices outside D coincide, and
none of D is a root or has any remaining reachable predecessor.

The screen compared final declaration names against tokens in all
surviving transitive clients of each removed file. No matches for
public declarations were found after stripping comments. This cannot
rule out changes in elaboration or account for new roots. Keep all
three savings conditional on checking the clients and linked closure.
In particular the stored exception provider must remain imported
even though ExceptionBind drops out. No theorem statements change.

| Group | Removed | Clients | Allocated B | Added imports B | Net saving B |
|---|---:|---:|---:|---:|---:|
| HighSource | 23 | 23 | 33,499 | 383 | 33,116 |
| OrdinaryHistory | 24 | 18 | 34,023 | 347 | 33,676 |
| OutsideTriple | 32 | 9 | 55,353 | 2,140 | 53,213 |
| Total | 79 | 50 | 122,875 | 2,870 | 120,005 |

Run `python3 -I -B docs/reduction/scripts/HistoryImports2752.py DIR REPORT`
on the FoldImports inputs. The 53 output lines give all import changes
and the three subtotals. SHA256 is
`e0113aed92898b54d889316fd9013175bb2aa6d9318d68e2503f0c57545fb047`.
The new charges leave old client allocations in place. No discount
for repeated import names across clients is assumed.
