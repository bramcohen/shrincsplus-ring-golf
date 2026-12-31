# T07 and T12. Compute the rare contribution by subtraction

This argument applies at the other five dates of both groups.
It replaces the extra candidate book considered in LoadRare2752
by a read of the existing broad certificate. It requires no
extra host computation and no comparison between the two phase
recurrences. Base d4529b5e4. Work in Alias29.Integer.Recover.

## Prefix and triangular identities

```lean
theorem splitSumm (f g h : Nat → Nat) (b : Nat)
    (e : ∀ i, f i = g i + if i < b then h i else 0) (n : Nat) :
    summ f n = summ g n + summ h (min n b)

def triangle (f : Nat → Nat → Nat) (n : Nat) :=
  summ (fun c => summ (f c) (n-c+1)) (n+1)

theorem triangle_split (f : Nat → Nat → Nat) (n : Nat) (hn : 7 ≤ n) :
    triangle f n =
      triangle (fun c a => if a+c < 7 then 0 else f c a) n +
      triangle f 6
```

Induct on n for splitSumm. The empty sums are zero. At i=n,
if n<b the last term contributes g n and h n and both prefixes
grow by one. Otherwise it contributes only g n, and min stays b.
Regroup by associativity and commutativity of addition.

In the triangle apply splitSumm to each row with b=7-c.
For every c, 7-c ≤ n-c+1 since n≥7. The unmasked terms in
the short prefix are exactly those with a+c<7. If c<7 this
prefix has length 6-c+1, otherwise it is empty. Apply splitSumm
again to the outer rows with b=7. The short part has seven
rows and equals triangle f 6. Do not use 6-c+1 outside c<7
without the mask, since at c=7 it is one, not zero.

## Use the broad row already paid for

```lean
def lowFee (q j k : Nat) (U : Nat → Nat) (c a : Nat) :=
  ceil (coef (pair 1^(q-k)) a c * plainTail (shape j) 0 k a c U)
    (2048^(a+c))

def residual (q j : Nat) (U W : Nat → Nat) (k : Nat) :=
  if q-k < 10 then rare 16 q j k U
  else W k - triangle (lowFee q j k U) 6

theorem residual_eq (q j : Nat) (hj : 3 ≤ j) (U : Nat → Nat) :
    residual q j U (fun k => broad 16 q j k U) =
      fun k => rare 16 q j k U
```

Fix k. The short branch is reflexive. Otherwise put n=q-k≥10.
Here start 16 j=0, blocked is always false, and the two original
sums have identical terms except for the degree mask. Their
limits are n+1 rows and n-c+1 columns. Apply triangle_split
with lowFee. Natural subtraction exactly removes the low part.
Keep the ceiling inside each term. For instance two half units
round up separately to two and together to one. The implementation
uses the original rare at n<10 since the number of retained
high terms is then at most 27, less than 28 in the low triangle.

## Transport to the existing stage statement

Use atWith as in LoadRare2752 with the first argument replacing
only the rare call. Set

```lean
def accelerated (q j : Nat) (U F W : Nat → Nat) :=
  atWith (residual q j U W) 16 q j U F

theorem accelerate_eq (q j : Nat) (hj : 3 ≤ j) (U F : Nat → Nat)
    (z : Tree) (hw : Tree.test (fun k => broad 16 q j k U) z = true) :
    accelerated q j U F (Tree.read (fun k => broad 16 q j k U) z) =
      fastAt 16 q j U F
```

Unfold accelerated, rewrite Tree.ok using hw, apply residual_eq
and finish by reflexivity. No read-hit assumption is needed.
At stage d=4 through 8 use j=11-d, U=memo v(d-1), F=memo c(d-1).
Move the existing w proof into that stage from Join. It tests the
broad tree directly, with no reference to the current q proof.
Thus the five modules remain mutually independent. For example
in Load15 keep

```lean
theorem w4 : Tree.test b4 z4 = true
theorem q4LL : Tree.test a4 t4.left.left = true
theorem q4 : Tree.test a4 t4 = true
```

The accelerated function with W=v4 is equal to a4 by the lemma.
Rewrite each quarter once, then apply Tree.join twice before
the terminal decisions. Recombine quarters as before. The proof
works for any partition, so a memory fallback can split further.

## Cost model

For each stage, split the 4961 keys of LoadPrefix2752 at midpoints
to depth six or four. Within each block count each distinct k once.
The baseline pair cost is max(0,(q-k+1)(q-k+2)/2−28), replaced by
its minimum with 28. Count five dates. The comparison at fixed
depth isolates the algebra from any increased sharing.

| Group | Old pairs | Complement at depth six | Complement at depth four | Old TR7 CPU s |
|---|---:|---:|---:|---:|
| T07 | 1329440 | 331365 | 95625 | 8768.26 |
| T12 | 465605 | 134430 | 39315 | 3430.12 |

At fixed depth six, weight each load's fractional pair cut by its
own clipped stage 4 through 8 body cost. This gives 6382.18 and
2434.12 CPU s multiplied by the fraction of work attributable to
these pairs. At 10 percent the scenario cuts are 638.22 and
243.41 CPU s respectively. No timing evidence yet determines
that fraction or the relative cost of low and high terms.
Subtract additional overhead in a paired comparison. Depth four
changes terminal decisions from 1600 to 400 on T07 and from 640
to 160 on T12. It does not by itself reduce the number of leaves.
These figures exclude dates 1 through 3 and their prefix savings.
