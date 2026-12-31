# Three choices suffice for the Terminal product

In [TerminalMenu](TerminalMenu2752.md) at 91e4dc739 keep the
actual TaggedCount guards. For every fixed k,h it suffices to try

    0 ≤ y ≤ min 2 (q−k),   x = 0,   z = q−k−y,
    ty = tag y,   tz = tag z,   tag n = if n=0 then 0 else 2.

Require k ≤ q. This is an exact maximum for every natural continuation,
so the charge for pruning is **0 μG**. No policy information is changed
between blocks. The theorem concerns TaggedCount. It does not authorize
a change of the physical distribution or a restriction of its support.

## Main Lean targets

In Reentry.Paired.Duty.RefinedGate with Polynomial open,

```lean
def peakTag (n : ℕ) : ℕ := if n = 0 then 0 else 2

def peakWindow (q k y : ℕ) : Window :=
  ⟨k,0,y,q-k-y,0,peakTag y,peakTag (q-k-y)⟩

def Below (P Q : Polynomial ℕ) : Prop := ∃ R, Q = P + R

theorem three_poly (u b q k x y z ty tz : ℕ)
    (hs : num u b ≤ 2 * (den u b / 4096)) (fit : k+x+y+z ≤ q)
    (hy : ty < 4) (hz : tz < 4) (ey : y = 0 → ty = 0) (ez : z = 0 → tz = 0) :
    Below (arrivalPoly ⟨k,x,y,z,0,ty,tz⟩ u b q)
      (arrivalPoly (peakWindow q k (min y 2)) u b q)
```

In Reuse.Later.Six with the above declarations open,

```lean
theorem tagged_three (u b q : ℕ) (F G : CountFee)
    (hs : num u b ≤ 2 * (den u b / 4096)) :
    TaggedCount u b q F G ↔
      ∀ k ≤ q, ∀ y ≤ min 2 (q-k), ∀ h,
        countRun u b q F h (peakWindow q k y) ≤ G h k
```

The condition hs holds for every u ≥ 2. For dates 0, 1–2, 3, 4
and later the respective pairs (num, den / 4096) are (0,u−1),
(u,u−1), (2u−1,2(u−1)), (32u−31,32(u−1)), (1,1).
This is a direct arithmetic check by cases. Use the explicit condition
hs when applying the theorem. It is false for u=1 at date 1.

## Factor comparisons

Work in the natural polynomial semiring of
[ArrPoly](../../src/Uniform2754ChainRadiusProofJointShiftArrPoly.lean).
Below is reflexive and transitive and preserved by multiplication,
addition and natural powers. For multiplication use the sum of the
two cross terms and the product of the two remainders. A witness
implies pointwise coefficient comparison by coeff_add.

Write d = den u b / 4096, E = X and L = X^(q+1). The actual factors
are 1 + a E + b L at these pairs (a,b), directly from enter and
rateUnit. Here C embeds natural coefficients.

| factor | badge 1 | badge 2 | badge 4 |
|---|---|---|---|
| Y for age 2 | (0,2d) | (0,4d) | (8d,8d) |
| Z for age 3 | (2d,2d) | (4d,2d) | (8d,2d) |

Write S for the spare with both coefficients num u b. Factor
comparison is componentwise by adding the two coefficient differences.
In particular 1 ≤ S ≤ Z₁, Y₁ ≤ Z₁ and each row is increasing.
Use the refined gate, whose spare is independent of the Window.

For either family F, let P(n) denote the palette at peakTag n.
It is 1 at zero, F₄ at one, and F₁^j F₂ F₄ at n = j+2.
At zero the guard forces tag zero. At one the alternatives use
F₁, F₂ or F₄. For n ≥ 2 the four tags yield respectively
F₁^(j+2), F₁^(j+1) F₂, F₁^j F₂ F₄, F₁^(j+1) F₄.
For tag 3, eraseThree gives 2 and trim changes badge 2 to 1.
Each alternative is below the third product by multiplying the
factor inequalities. This uses the actual refined trim convention.

## Redistribution

Write Y(n), Z(n) for the peak palettes. Then
Y(y) = Y(min y 2) Y₁^(y−2), by the three cases above.
Also Z(n) Z₁ ≤ Z(n+1) for every n, because the added factor is
F₄ at zero, F₂ at one, and F₁ thereafter. Induct on t to get
Z(n) Z₁^t ≤ Z(n+t).

The two inactive factors in blockProduct are 1. Put
s = q−k−x−y−z. By the palette comparison the polynomial is below

    Y(min y 2) Y₁^(y−2) Z(z) S^s.

Replace Y₁ and S by Z₁ and insert x further Z₁ factors using
1 ≤ Z₁. Combine powers. The second palette now has count
z+(y−2+s+x) = q−k−min y 2 by fit. This is exactly three_poly.

## Payment and converse

Use arrivalRead to transport coefficient inequalities to incomingWord.
This avoids any comparison of packed integers with differing bases.
At fixed n the two dot functions are identical because k is unchanged.
All terms are natural. If the original line is active, k+x+n ≤ q
implies k+0+n ≤ q. Multiply each coefficient inequality by the
unchanged dot and the common denominator factors, then sum. An inactive
line contributes zero. Sum over n to bound countRun. The reduced
choice min y 2 is legal by fit. Conversely every reduced choice has
k+y+z = q and satisfies the tag and finite-index conditions, so it is
an original choice. This proves tagged_three in both directions.

## Replay

Run `python3 -I -B docs/reduction/scripts/TerminalThree2752.py`.
For u in 16,32,64 and dates 0 through 7 it checks every bivariate
coefficient on the original support, including degree zero. The script
keeps E and L independent, which also implies the comparison after
substitution. Both incoming flags use the same coefficients.

| q | legal rows including flags | retained rows | coefficients checked |
|---|---:|---:|---:|
| 3 | 340 | 18 | 29,064 |
| 4 | 830 | 24 | 98,448 |
| 5 | 1,722 | 30 | 269,136 |
| 6 | 3,192 | 36 | 634,032 |

The implementation must enumerate just these y values to realize
the work reduction. No source or build-time credit is assumed.
