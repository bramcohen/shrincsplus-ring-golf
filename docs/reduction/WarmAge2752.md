# Computing all Warm third-age rows from one base vector

Work in Adjusted.Tight.Forward at 726563367. Fix a fine input to
[warmBlock](WarmProduct2752.md) and an outcome (i,p) of the second
age scan. Put D = s.base.three − s.three, M = s.three,
C = q − s.base.size, and r = current u (index date). The remaining
rank price F(n) vanishes for n ≥ k. For fixed younger fields it is
independent of C,D,M because compress discards the third age.
The remaining charge at offset i is

    lift M 4 (lift D 2 (lift C r F)) i.

Indeed expand dualScan for the third age, then the free scan. The
arrival argument is i + marked + unmarked + free. The extra marked
argument of the third scan is ignored. Preserve i,p at the outer scan.

## Exact rate substitution

For any rational rates a,b, write X for lift 1 a G and Y for
lift 1 b G. Then Y(i) + a Y(i+1) = X(i) + b X(i+1) by commuting
the two one-step lifts. If G vanishes from k on, this triangular
identity determines Y uniquely, starting with Y(k)=0. It requires
only the old vector X. For example a change from one free factor
to one unmarked factor uses a = r and b = 2. Changing one unmarked
to one marked factor uses a = 2 and b = 4. All other factors commute
by liftSwap. Thus for N = C+D+M fixed, start with lift N r F.
For each D+M from 1 to N convert one more r to 2, then convert
2 to 4 on a copy when M = 1. Repeated conversions also cover M > 1.
Restore the unmarked vector before advancing to the next count.
This retains the persistent counts exactly, costing 0 additional μG.

```lean
def substitute (a b : ℚ) (X : ℕ → ℚ) : ℕ → ℕ → ℚ
  | 0, _ => 0
  | d+1, i => X i + b * X (i+1) - a * substitute a b X d (i+1)

theorem substitute_eq (a b : ℚ) (G : ℕ → ℚ) (k : ℕ)
    (cut : ∀ j, k ≤ j → G j = 0) (d i : ℕ) (fit : k ≤ i+d) :
    substitute a b (lift 1 a G) d i = lift 1 b G i

theorem age_scan (C D M : ℕ) (r : ℚ) (F : ℕ → ℚ) (i : ℕ) :
    dualScan (D+M) M (fun j _ => scan C (Cohorts.unit C r) (fun l => F (i+j+l))) =
      lift M 4 (lift D 2 (lift C r F)) i
```

Prove substitute_eq by induction on d generalizing i. At zero use
liftSucc and liftZero, then cut at i and i+1. At successor substitute
the induction hypothesis at i+1 and use the triangular identity.
The cutoff passes through any lift by expanding the sum, since every
input is at least the output index. A descending in-place traversal
must save X(i+1) before overwriting it. This takes k updates per rate
change and O(k) scratch space, independent of the scan lengths.
Use exact arithmetic or verify the additive identity at every entry.
Rounding both vectors up before subtraction is unsafe.
