# Exact terminal sharing at Product block eleven

At fixed q and lane r, write G(k,t) for the natural guard fee leaf
with t side arrivals capped at four. Use the **fee** law with the
common pin from [Quiet](Uniform2754WorkerThreeQuiet.md), including
all three exceptional histograms. This compression acts after that
comparison. It does not prove a physical pin or conflate fee and
positive part.

If k<4 the arrivals read h,w and q−k−(x+y)−h−w, so only x+y is
needed from the blocked pair. If k≥4 the guard mean is (1,1)
and guardHist is none at every t. Thus all five leaves at given k
and r agree, including lane zero. With D=79872, each trial has rates
D−p and p below the absorbing bucket, and D at bucket four. Starting
from total one, the distribution has total D^(q−k−x−y) on support.
The common factor cancels from numerator and denominator **before**
ceiling. Even an off-support row with w>n would use too many trials,
so keep the support hypothesis.

Use Uniform2752FinalPProductCellCommon with
Uniform2754.ChainDetailed.Product.CellCommon and
Uniform2754.ChainCompact.Mix open.

```lean
def trial (row : List Nat) (p : Nat) :=
  match row with
  | [a,b,c,d,e] =>
    let u := 79872-p
    [u*a, p*a+u*b, p*b+u*c, p*c+u*d, p*d+79872*e]
  | _ => row

theorem mass (rates : List Nat) (a b c d e : Nat)
    (ok : ∀ p ∈ rates, p ≤ 79872) :
    ∃ A B C D E : Nat,
      rates.foldl trial [a,b,c,d,e] = [A,B,C,D,E] ∧
      A+B+C+D+E = 79872^rates.length * (a+b+c+d+e)

theorem arrival_mass (h w f : Nat) :
    ∃ A B C D E : Nat,
      arrivals h w f = [A,B,C,D,E] ∧
      A+B+C+D+E = 79872^(h+w+f)

theorem same_blocked (q : Nat) (g : NatBank) (s t : State) (r : Nat)
    (hk : s.k = t.k) (hb : s.x+s.y = t.x+t.y)
    (hh : s.h = t.h) (hw : s.w = t.w) :
    guardNumWith q g s r = guardNumWith q g t r ∧
    guardDen q s = guardDen q t

theorem flat_guard (q : Nat) (g : NatBank) (s : State) (r z y : Nat)
    (hs : count s ≤ q)
    (flat : ∀ i, i < 5 → g.get (guardIdx s.k i r) = z) :
    guardNumWith q g s r ≤ y * guardDen q s ↔ z ≤ y * (1 <<< 204)
```

Prove mass by induction on rates, generalizing the five coefficients.
Collect the terms of each old bucket with distributivity and use
p+(79872−p)=79872. Apply to the three replicate lists of arrivals
with p in {1920,480,240}. For same_blocked rewrite successive
subtractions as subtraction of a sum. For flat_guard put n=q−k−x−y−h.
By hs we have w≤n so h+w+(n−w)=n+h. Expand the five-term zip and
factor out z using flat. Cancel the strictly positive power via
Nat.le_of_mul_le_mul_right or the corresponding iff. The result
compares to any integer y, hence also preserves the least one.

For cap c=min(q,9), the small-k keys number
Σ_{k=0..3} binom(c−k+3,3) by slack in (x+y,h,w).
Add min(c,8)−3 large keys. For c=6,7,8,9 respectively this gives
198,299,430,594 compared to 462,792,1287,2001 guard rows.
Across the 40 cells the full support scan falls from 76,578 to
22,905 keys before sharing equal loads between widths. There is
zero μG premium. This is a key count, without a build cost claim.
