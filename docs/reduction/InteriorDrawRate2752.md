# Choosing an Interior first rate from the draw

The reference menu cannot literally be one function of the large
set simultaneously at all numeric rates. Consider the nontriple
u = 16, q = 22, j = 1, e = 4 calculation with zero flags. The front
coefficients are (24,0) and the exit limit is 6, giving rate 24 at
incoming count zero and 23 at count one. For the sieve profile with
m = 7, eta = 0, g = 36 the demand is 92. We have

```lean
open Uniform2752InteriorBandSieveUpperRef in
theorem menu_split :
    ((small 22 24 7 92 36).map Prod.fst = some 11) ∧
    ((small 22 23 7 92 36).map Prod.fst = some 12)
```

Use kernel decision. The loop has d = 3744. At length 11 the test
compares 2048·4·3744 to (r−18)·432·12288. The former lies strictly
between the two latter values. Both loops continue through length
10 and length 12 exhausts demand. This example concerns the numeric
inputs. Physical occurrence of both draws with the same set is
unproved. A different common dominating quote might also work.

In History at 13f413ef6 define the following source.

```lean
def drawSource (k : Fin 3) (q : ℕ) (lo : 4 ≤ q) (hi : q ≤ 28)
    (rate : Bucket q → Ticket → ℕ) : Source k q where
  size := hi
  get a r := onTape k a r (placement k a r) (menuAt q (rate a r))
  facts a r e _ := tapeFacts lo hi (completeAtLoad q) e
    (placement k a r) (menuAt q (rate a r))

theorem draw_length {k : Fin 3} {q : ℕ} (lo : 4 ≤ q) (hi : q ≤ 28)
    (rate : Bucket q → Ticket → ℕ) {a : Bucket q} {r : Ticket}
    (e : interiorD k q a r) :
    let A := thinned k a r (deepDate k a r)
    ∃ tail, trial q (rate a r) A = some tail ∧
      Legal q A.card (firstBudget q A) tail.1 ∧
      ((drawSource k q lo hi rate).get a r).length = tail.1
```

Apply menuExact lo hi e (rate a r). The projected length unfolds
to the clipped menu at the date whose val is deepDate by definition.
Source.facts applies separately at each draw, so there is no new
averaging or union cost. The rate may depend on the physical state
including incoming count and flags. It must be chosen before the
recipe samples marker orders. One function is fixed across all cases.

## Consumers

In separate_tickets of InteriorSeparate2752 generalize the first
existential to `∃ (S : Source k (i.val+1)) (f : Kernel),` and remove
the local definition of S. Name this separate_sources. The same proof
uses the supplied S in unroundedPair. The numeric-rate theorem follows
by supplying fromTickets. A draw-dependent one uses drawSource.
Likewise in grouped_tickets, quota_tickets, grant_tickets and
proposal_tickets replace the rate existential with S of that type,
delete the local definition of S, pass S in place of rate and use S
directly in grouped_pair. All later hypotheses remain verbatim.
This generalization preserves the use of a single source throughout
each pair. It does not provide the rate computation or a SourceCheck.
