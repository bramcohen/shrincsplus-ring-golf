# Restrict initial scopes without combining signer modules

Use d92a4a6c3 and only the 36 SignLogCapChild modules whose edited
source is measured below. Preserve the complete import list and every
declaration from the first definition, structure or theorem through
the last proof. Append the 98 axiom queries before closing LogRows.
No new theorem is required in the build. This trial does not assume
the grouping of ProofHeaders2752.

## Backward check

At the end of the initial scope prefix mark every identifier in the
body. Traverse commands backwards. Keep all unrestricted opens and
renamings. In a selective open keep all marked names and mark the
namespace identifiers if the open remains. In a variable command
traverse groups from right to left. Keep the whole group if any name
is marked, adding the type identifiers before testing preceding
groups. Keep every other command. Extra marks are allowed. Treat
qualified occurrences as marking the components too.

The set step can be stated in Lean as

```lean
theorem skipGroup {α : Type} (later marked bound : Set α)
    (covers : later ⊆ marked) (unused : Disjoint bound marked) :
    Disjoint bound later := unused.mono_right covers
```

Here later contains every token in the surviving suffix. The base
case is equality with the body tokens. On skipping, the suffix stays
unchanged and the displayed lemma excludes every bound name. On
retaining, the new suffix tokens are contained in the union of its
previous marks and the retained tokens. This inductive argument
also handles a type referring to a previous group. No statement
about implicit elaborator dependencies follows from token absence.
Require the queue to check every edited module, and reject any
changed resolution or statement in integration.

## Size

The selected files use one LogRows namespace, no nested sections
and only simple theorem declarations. They cost 163,809 raw bytes
before and 125,234 after, including 2,781 bytes of new queries.
The frozen Programs allocation is 112,156. Even the smaller raw
source exceeds it. At the same retained fraction the estimated
saving is floor(38575 × 112156 / 163809). Hold the current charge
until checking the actual layout and live declarations. In particular
do not combine this estimate with the full shared header allowance.
