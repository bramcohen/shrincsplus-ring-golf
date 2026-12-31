# Compare reached payments at their common row

In Uniform2752NonceReachedCatalog at f5eb03ca3 the actual goal for a
fixed receipt rule is ReachedComparisonsBy. The two traces, ticket
equalities and both rule witnesses are available before the comparison.
They must remain the very same receipts. Use the following in the
Installed.ReturnChoice.Source namespace, with the opens of
Uniform2752NonceReachedCatalog and Uniform2752NonceReachedReads.

```lean
variable {V : Type} {s : Source V} {D : Finset Query} {rule : ReceiptRule}

theorem reachedByRow :
    s.ReachedComparisonsBy D rule ↔
    ∀ (w v : Trial Empty) m n z y, s.Reached D w m z → s.Reached D v n y →
      ∀ q, q = issuedKey w m z → q = issuedKey v n y →
      ∀ l r : Receipt, l.At s w m q z → r.At s v n q y →
        Traced l → Traced r → rule w m z l → rule v n y r → l.Shared r →
        s.catalogGuard q → l.Calls → r.Calls →
        l.x.rowIndex = r.x.rowIndex → l.Comparisons r
```

Forward, discard the last four inputs and use the original comparison.
Backward, use Reached.guard on the left At proof. The ticket word
and place give the physical pick and the trial's kept bit gives
activity. Use Receipt.callsOf on each trace separately. Each search
occurs in that trace and has register ten equal to one. The tag
equivalence supplies the upper flag, and selection supplies the
upper witness. Finally apply Receipt.Shared.row to the given shared
projection. Paid.rowIndex reduces to the same expression by rewriting
the word and place. Feed all four facts to the strengthened comparison.
No proof of the owner's winning order appears in these steps.

This is an alternative interface for §9.3 on the issued route. It
does not prove PaidOrder or the remaining field comparisons. Keep
the paired root and child hypotheses of [TicketPaths](TicketPaths2752.md)
for any use of synchronized descent. For example, arbitrary states
with the same row and distinct register 17 values already have
distinct left observations at the top. Neither row equality nor
successful upper searches provide that pointer equality.

## Conditional source exposure

In [ResidualImports](ResidualImports2752.md) omit just the two
ReaderInstalled roots named below, then explicitly protect Genuine
for §4.5.3.4. Sections 4.5.1 and 4.5.5 use the older universal route.
Section 8.2.5.4.4 specifically assumes universal Placed. Use the
issued path of 8.2.5.4 instead. The old §9.3.1 order proof remains
available separately if a physical comparison still needs it.
Do not retire the remaining obligations of §§4.5.6–7 or 8.2.5.4.

| Roots omitted | Files | Programs B | Reduction B | Gross B |
|---|---:|---:|---:|---:|
| CatalogGrid | 8 | 2,606 | 30,886 | 33,492 |
| OfferOrder | 2 | 6,024 | 0 | 6,024 |
| Both | 51 | 121,064 | 66,421 | 187,485 |
| Both with Genuine protected | 48 | 119,468 | 60,570 | 180,038 |

The traversal starts with every surviving root. Each new vertex
is reached by appending one edge, and induction on path length
puts every reachable vertex in the final closed set. The script
checks the original reachability and absence of incoming edges from
survivors to the lost set. Genuine restores Node and Seed as well.
The two single-root cuts cannot be summed to obtain the joint cut.
Recompute after integrating the new producer and all actual roots.
Charge any replacement source and do not combine with header or
receipt savings on the same files. No FullRoute credit here.

Run `python3 -I -B docs/reduction/scripts/IssuedRoots2752.py DIR REPORT`
with the ResidualImports inputs. The 52 lines have SHA256
`c21d1b042d354a6d44fd3e1eac43110991a29444ae4d55df656bd2881ff7d911`.

## Producer overlay at 2021458f8

The optional module Uniform2752NonceReachedRow costs 1,652 raw bytes.
Apply reachedByRow.mpr when the downstream argument needs the guard,
two calls and common row. The conditional gross difference less this
file is 178,386 B before any other reconnection costs. Keep the
remaining producer increments in ShellInterfaces2752 separately.

Append `--producer` to the command above with both Git objects
available. The 55 lines have SHA256
`cf45281febc730a6a34733bd922ee14eefa173c0bafa51f0c6ad4ffbdb4efce2`.
All 206 changed Lean files since 5ea4461d9 are tested as roots.
Of these, 89 already have a retained allocation. The other 117
use 538,046 raw bytes. These figures include the new module and
overlap the incremental section 5 measurement. Do not add them.

The header parser finds 153 distinct imported modules outside
the edits, all in the retained graph. The union of the edits and
the retained graph is closed under the projected edges. Indeed,
an edited module imports only into that union, while any unchanged
module still follows its edges in the frozen projection. Induction
on path length therefore excludes a return to any of the 48 lost
modules in this overlay. This says nothing about a change to an
unchanged module's imports, missing generated modules, the validity
of the frozen projection or an additional root in final integration.

## Comparison overlay at 4bd0292a0

Use both `--producer --comparisons` for the same check through the
attached upper comparison. The 55 lines have SHA256
`b9c1187f3177b7c72fda47e2032b4cc4517789666375d277ae521033eb91838c`.
Of 219 edited roots 89 are retained and 130 take 567,868 B outside
the original graph. All 161 external imports are retained. The same
closure proof therefore applies to the extended set. The increase of
29,822 B is already in section 9 of [ShellInterfaces](ShellInterfaces2752.md).
Indeed adding the 1,652 B reached row and the separate 3,379 B charged
at 48f281f1c gives exactly 34,853 B. The separate module lies outside
the 219 changes. Its only import ReaderInstalledRunGrid2752 is also
retained, checked separately in the same invocation.
