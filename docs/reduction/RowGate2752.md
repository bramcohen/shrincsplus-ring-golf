# Common gates on the uniform reference rows

Use the namespace and opens of ReaderMeasureMean2752 at
`bramcohen/astra-w21-measure` `db06cde4d`. This supplies the comparison
in [CommonGate](CommonGate2752.md) directly on the population of
ReaderMeasureCount2752. No equivalence between Common.Grid and
Common.Rows is needed.

## Statement

```lean
namespace Common
variable {d : Draw} {V : Type} (m : Common d V) (n : ℕ)

theorem row_families (ω : m.Rows n) (a s : Fin (2^128)) :
    (m.atCell n ω a s).fams = (m.data ω.1.1).fs (m.opening ω.1.1)

theorem row_columns (ω : m.Rows n) (a s b t : Fin (2^128)) :
    (m.atCell n ω a s).Δ = (m.atCell n ω b t).Δ ∧
    (m.atCell n ω a s).fams = (m.atCell n ω b t).fams ∧
    (m.atCell n ω a s).bg = (m.atCell n ω b t).bg

theorem usable_columns (Us : m.Rows n → Prop)
    (ω : {r // Us r}) (a s : Fin (2^128)) :
    (m.atCell n ω.val a s).Δ = m.delta n ω.val ∧
    (m.atCell n ω.val a s).sk = key a s
end Common
```

## Proof

Write S = m.book.space and z = S.cell n ω (a,s). The first component
of S.location n ω (a,s) gives S.exterior n z = ω.1. Project the first
coordinate to obtain e : z.1.1 = ω.1.1. The second component of location
identifies the column. Neither equality identifies the entire leaf.

Unfold atCell and Book.gate. Apply Site.gate_families at m.book.atIndex
z.1 with column z.1.2.1 and words z.2.1. Its right side reduces by
Common.book to (m.data z.1.1).fs (m.opening z.1.1). Compose with congrArg
of the function sending i to (m.data i).fs (m.opening i) on e.
This proves row_families without transporting any free word along e.
The same congruence with i mapped to (m.data i).bg (m.plan i)
(m.options i) gives the common background by the gate definition.
Compose the two instances of each result with the second reversed.
For the first conjunct of row_columns compose cell_layer directly in
the same order. For usable_columns pair cell_layer and cell_key on
ω.val. No property of Us is used. Consequently the prescribed-word
argument in [CommonGate](CommonGate2752.md) applies after rewriting
both families to this same row expression.

## Population application

Take n = Q − 6 and B = m.book over the start draw of ReaderMeasureCount2752.
For gridBounds_of_place_pop in [ReaderPopulation](../../src/ReaderPopulation2752.lean)
use Ω₀ = B.space.Rows n, finite by the sigma of finite reference
fibres and nonempty by Space.rows_nonempty. Take Us = active hb C coin
tree B n and Tg = tags hb C coin tree B n c sel. Under LocalRows the
count binder is exactly discarded. The live implication is prepared's
second component followed by its first projection. Choose the four
functions on usable rows by projecting r = ω.val and using m.delta n r,
r.1.2, m.tree r.1.1 and Desk.labels respectively. Use m.atCell n r
for G. The preceding conjunction supplies hΔ and hk. Unfolding the
pointwise grid destination on these arguments gives m.physical n r.
ReaderMeasureDestination2752.on_cell then identifies the exchanged table.

For an observable g on leaves, Space.mean gives its full grid average
as the weighted sum. If a reward instead has form G i T for fine index
i and destination table T, Common.physical_mean gives the weighted sum
on the original table. These are full-population identities. In
particular one cannot restrict the average to usable rows for free.
An unusable-row mask can be moved inside the leaf sum by location,
but moving it through the table permutation needs invariance or a
representation through i and T. The source bound, LocalRows, the
choice of Common and the installed observation remain separate goals.
