# Reusing a fiber in the partial menu replay

The validity step in PhysicalMenu2752 only changes the eligibility predicate.
In namespace Uniform2754.Menu.Transport.Probe with Finset open use

```lean
theorem reuseFiber {A B : Type} (s : Finset A) (f : A → Finset B)
    (u v : A → Prop) [DecidablePred u] [DecidablePred v]
    {p : Σ _ : A, B} (hp : p ∈ (s.filter u).sigma f) (hv : v p.1) :
    p ∈ (s.filter v).sigma f
```

Expand both sigma memberships and both filter memberships. They become
(p.1 ∈ s ∧ u p.1) ∧ p.2 ∈ f p.1 and (p.1 ∈ s ∧ v p.1) ∧ p.2 ∈ f p.1.
Replace the middle proof by hv. For partial_average take s = box E,
f x = allowed E (q x).1, u = wins r and v = hit q. A witness j with
r p.1 = some (j, p.1 j) gives q p.1 = (j, p.1 j), hence hv. This
moves the reuse of the second component into a proof polymorphic in B
so no concrete menu is reduced.
