# Freeze the rate inside every Interior trace bill

Use History and the opens of InteriorParamCheck. Throughout bind
`{k : Fin 3} {q : ℕ} (lo : 4 ≤ q) (hi : q ≤ 28)`,
`(Q : Case → Program.Trace State 11 → ℕ)`,
`{c : Case} (hc : c ∈ cases selected k q)` and
`(u : Program.Trace State 11)`. Generalize traceRate_eq of
InteriorMenuTrace2752 by replacing only its nz premise with

```lean
    {R : Bucket q → Ticket → ℕ}
    (nz : (drawSource k q lo hi R).family.mass x a r ≠ 0)
```

The conclusion is unchanged. The proof applies verbatim because
the base of every source of this form is definitionally independent
of R. In particular it applies to the constant rate Q c u.

Write D and L below as local notation for these two expressions.

```lean
drawSource k q lo hi (traceRate k q lo hi Q)
fromTickets k q lo hi (menuAt q (Q c u))
```

```lean
theorem frozen_mass {x : Desc k q} (hx : x ∈ members D.family c u)
    (a : Bucket q) (r : Ticket) :
    D.family.mass x a r = L.family.mass x a r

theorem frozen_split {B : Fin 11 → Type} [∀ i, Fintype (B i)] {Y : Type}
    (code : Desc k q → Bucket q → Ticket → ∀ i, B i)
    (pair : Desc k q → Bucket q → Ticket → Y) (z : ∀ i, B i) (y : Y) :
    splitDraw D.family c u code pair z y = splitDraw L.family c u code pair z y

theorem frozen_supported :
    supported D.family c u ↔ supported L.family c u

def thawQuote {g : ℕ → ℚ} {w : ℕ → State → State → ℚ}
    {B : Fin 11 → Type} [∀ i, Fintype (B i)]
    (d : Quoted L c u g w B) : Quoted D c u g w B
```

Include hc explicitly even where it occurs only in proofs. The
members sets agree definitionally since paths and key are independent
of the source. Unpack hx by mem_filter twice to get trace c x = u
and Matches. If traceRate k q lo hi Q a r = Q c u, the recipes at
a,r agree by rewriting that equality in onTape. The two masses then
agree by unfolding Family.mass, Source.family and rewriting the
recipe, since the event proposition is also identical. Otherwise
each mass vanishes. Indeed either nonzero mass gives the excluded
equality by the generalized traceRate_eq and the trace equality.
Use R constant for the second application.

For frozen_split apply function extensionality at a,r. The two inner
filtered sets agree by extensionality, mem_filter and frozen_mass
on members. The outer pair filter stays fixed. Use sum_congr and
frozen_mass at each remaining member. For frozen_supported preserve
the same member and draw in both directions and rewrite frozen_mass.
For thawQuote copy law, fit and code, and take the same cost witness
from d.price at every argument. Rewrite only the TokenSlice draw by
frozen_split. No comparison of costs or change of the string law
is needed.

This permits a different constant quote proof per trace in
SourceCheck.slices without paying for a union over possible rates.
It does not let one change the source for a whole case separately
or select a rate from the sampled string code.
