# Sum the partial probe bounds at the existing reader rate

Use the Seed namespace and opens of ReaderMenuGrid2752 at fea73fa26.
In [ProbeFlow](ProbeFlow2752.md) the rational function is named
winningMass in the combined source. Reserve wins for the proposition
in ReaderPartialProbe2752. The two return types differ.

```lean
theorem flow_eM {Ω A S C : Type} [Fintype Ω] [Fintype A] [Fintype S] [Fintype C]
    (M Z : Ω → A → S → ℚ) (D Y : C → Type)
    [∀ c, Fintype (D c)] [∀ c, DecidableEq (D c)] [∀ c, Fintype (Y c)]
    (E : ∀ c, D c → Finset Label)
    (K : ∀ c, (D c → Label) → Y c → ℚ)
    (r : ∀ c, (D c → Label) → Y c → Option (D c × Label))
    (scale : C → ℚ) (nonneg : ∀ c, 0 ≤ scale c)
    (small : ∀ c j, (E c j).card ≤ 24)
    (pos : ∀ c x, x ∈ box (E c) → ∀ i, 0 ≤ K c x i)
    (flow : ∀ c x, x ∈ box (E c) → ∀ j u, u ∈ allowed (E c) j →
      let y := Function.update x j u
      CanMove (K c x) (K c y) (requests (r c x) j (x j)) (requests (r c y) j (x j)))
    (cover : (∑ ω, ∑ a, ∑ s, M ω a s) ≤
      ∑ c, scale c * ∑ x ∈ box (E c), weight (E c) x *
        ∑ i, winningMass x (K c x i) (r c x i))
    (charge : (∑ c, scale c * ∑ x ∈ box (E c), weight (E c) x *
        ∑ i, if (r c x i).isSome then K c x i else 0) ≤ ∑ ω, ∑ a, ∑ s, Z ω a s) :
    (∑ ω, ∑ a, ∑ s, M ω a s) ≤ readerGamma * ∑ ω, ∑ a, ∑ s, Z ω a s
```

Apply cover. In each class c use flow_average, multiplying on the
left by the nonnegative scale. Sum and pull the common ceiling to
the right. It is nonnegative since exact_limits gives both the
numerator bound and strict positivity of the denominator. Apply
charge and commute the product. The two constants agree by reduction
at ReaderPath2752. A step index can be part of C. No common lift type
or hidden domain is necessary. The physical inequalities cover
and charge are assumptions, including for zero-weight classes.
