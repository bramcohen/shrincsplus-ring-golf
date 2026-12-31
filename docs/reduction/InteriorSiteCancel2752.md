# Interior short separation after cancellation

In History.Sites, short_arith at a81b2441e uses an equality named
same in both branches without introducing it. Keep the statement

```lean
theorem short_arith (base a b i : Nat) (ha : a < 1024) (hb : b < 1024) (hi : i ≤ 1) :
    (base+a)%2049 ≠ ((base+b)%2049+1024+i)%2049
```

Remove the inner modulus by Nat.mod_add_mod after reassociating.
Apply congruent to the putative equality. For its witnesses u,v
the missing step is

```lean
have aligned : base + (a + 2049*u) = base + (b + (1024+i) + 2049*v) := by
  simpa only [Nat.add_assoc] using h
have same := Nat.add_left_cancel aligned
```

Indeed a < 1024 ≤ b+(1024+i) < 2049. If v < u the right side
after cancellation is strictly below 2049·(v+1), hence below or
equal to the lower bound 2049·u on the left, with strict inequality
overall. If u ≤ v the left side is strictly smaller because the
residual a is smaller. These are the two inequalities already used
in that proof.
