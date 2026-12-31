# Invert the two inner Incomplete sums

In Uniform2754.IncompleteBlockFold keep x as the free coordinate. In
the merged case several pairs x,y give the same output. For example,
v.j=v.e=0 and s.u=1 allow (0,1) and (1,0) at cap one and a=k=z=0.
Choosing a single split would lose one term.

```lean
def readY (B : Block) (v : Mon) (s : Cut) (x : ℕ) :=
  min B.cap (if B.merge then s.u - (v.j - v.e + x) else s.c)

theorem target_sum (B : Block) (a : ℕ) (v : Mon) (s : Cut) (x : ℕ)
    (F : ℕ → ℕ → ℚ≥0) :
    (∑ y ∈ range (B.cap+1), ∑ z ∈ range (B.cap+1),
      if target B s.k a v x y z = s then F y z else 0) =
    let y := readY B v s x
    let z := min B.cap s.d
    if target B s.k a v x y z = s then F y z else 0
```

Both candidates lie in the ranges. On any matching pair substitute
the output into the coordinate expressions. The d coordinate forces
z. If merge is false the c coordinate forces y. Otherwise the u
coordinate equals (v.j−v.e+x)+y, so removing the first summand
recovers y. Clipping has no effect on a matching pair. Apply
sum_eq_single on y and then z. Every off-index term vanishes.
For groupValue put the remaining guards and the complete weighted i
sum inside F. The guarded summand agrees by splitting on target
equality. Keep the x sum and every occurrence in the monomial list.
The two inner loops of length cap+1 become one guarded read. No
denominator, sign or rounding assumptions enter and the charge is exact.
