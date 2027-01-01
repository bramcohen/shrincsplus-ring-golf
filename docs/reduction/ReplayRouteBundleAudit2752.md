# S.2 replay route bundle audit

**Verdict SOUND by source inspection at
`8b0dacbaa7d071a257afaa6555f6f12c14ceb691`.**
The checked roots are `route19`, `route16`, `route20`,
`route15` and `route21` in the corresponding
`Uniform2754ReplayVerified` modules.

For each bundled load n, the assembled `SizeBundle n`
contains the ten width-16 page size facts and the last-page
facts at widths 32 and 64. The module's `rowOK` is at the
zero-based index n−1. Its three width cases use the corresponding
result for `finishAt` at parameters 0 and 16, checked against
the full-early literals. In particular the size and value
certificates are about the same load throughout.

- `route19` applies the next constructor with size 19 and
  row index 18, giving `External.Final2754.Route 5119`.
- `route16` applies the fallback constructor with sizes 16
  and 19 and row indices 15 and 18, giving
  `External.Final2754.Route 5299`.
- `route20` builds `replayOK five` by adding index 19
  to the four-policy support. That support uses index 15
  and the three-policy indices 16, 17, 18. The size and value
  checks for loads 17 and 18 already come from
  `Uniform2754Certified` through `threeOK`. Dedicated
  ReplayVerified17 and ReplayVerified18 modules are absent
  at the audited revision. The data are supplied under
  the other module name.
- `route15` supplies index 14 to `sixOK` and uses
  `route20` for the inherited support. This is exactly
  `replayOK six` for loads 15 through 20.
- `route21` adds index 20 to `sevenOK`, inheriting
  `route15`. The result is `replayOK seven` for
  loads 15 through 21.

The two numbered routes and the replay predicates have distinct
result types. The funding theorem consumes the numbered route
with its own screened and pooled inputs. The replay proof supplies
the selected indices to `replayCertified` and `replayTables`,
which still use their corresponding plan and price definitions.
The source wiring checks above leave the separate numeric pricing
and final submission assembly to their own suppliers.

The five roots print axioms in source. I did not rerun the
size and value checks or obtain a VM or axiom result.
