# Cancelling the shared offset in the short-site exclusion

W22 interior | stage 2 | astra-w22 | high integration risk | 0 incremental μG, bytes or CPU credit

The existing statement in Uniform2752InteriorParamSites is

```lean
theorem short_arith (base a b i : Nat) (ha : a < 1024) (hb : b < 1024) (hi : i ≤ 1) :
    (base+a)%2049 ≠ ((base+b)%2049+1024+i)%2049
```

Assume equality. Reassociate the shift and remove the inner remainder under the outer remainder. The existing congruent lemma gives naturals u and v such that

    (base+a)+2049*u = ((base+b)+(1024+i))+2049*v.

Reassociate only the sums beginning with base and cancel base on the left. The missing local fact in both branches is exactly

```lean
have same : a + 2049*u = b + (1024+i) + 2049*v
```

If v < u, the right side is strictly below 2049 + 2049*v since b ≤ 1023 and i ≤ 1. This is at most 2049*u and hence at most the left side. If u ≤ v, then a < 1024 ≤ b+(1024+i) while 2049*u ≤ 2049*v. The left side is strictly smaller. Both contradict same. No bound on base is required. No declaration type changes.
