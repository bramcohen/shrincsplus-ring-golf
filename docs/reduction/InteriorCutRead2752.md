# Read the rounded suffix or finish a separate Interior evaluation

Use Uniform2752InteriorBandTargets over the flag and block
inductions of InteriorSuffixRound2752. Open Uniform2752InteriorBandValue.
First apply suffix_le with flag_le to get the unconditional relation
for any list. No bound on the number of blocks is needed.

```lean
theorem suffix_read (d f : ℕ) (x y : Vec) (bs : List BlockIn) (g i : ℕ) :
    let a := bs.foldl (qblockStep d f) ([(0,qvec x),(4,qvec y)],[])
    let b := bs.foldl (blockStep d f) ([(0,x),(4,y)],[])
    PairLE (qat ((qlookup a.1 g).getD []) i) (at0 ((lookup b.1 g).getD []) i)

theorem zip_le {v : QVec} {w : Vec} (h : VecLE v w) (init : List ℕ)
    (a : ℚ) (b : ℕ) (le : a ≤ b) :
    (init.zip v).foldl (fun s p => s + (p.1 : ℚ) * p.2.2) a ≤
      (((init.zip w).foldl (fun s p => s + p.1 * p.2.2) b : ℕ) : ℚ)

theorem recur_of_value {d f : ℕ} {x y : Vec} {bs : List BlockIn}
    {init : List ℕ} {z : ℕ} (ev : value d f x y bs init = some z) :
    RecurTarget d f x y bs init
```

For suffix_read take the first projection of the state relation.
Apply read_le at g with empty vectors and vec_at. For zip_le induct
on h generalizing init and the two accumulators. Either list ending
returns the accumulator comparison. Otherwise cast the new natural
accumulator using Nat.cast_add and Nat.cast_mul, then add le to the
second coordinate comparison multiplied by the common nonnegative
initial weight. The two lists may be shorter or longer than init.
For recur_of_value take z and ev. Unfold value in a copy of ev and
split on the emptiness test. The failure case contradicts ev. In
the other case use Option.some.inj, the same read_le comparison at
flag zero, and zip_le with both accumulators zero.

In Bands.Inputs, with those namespaces open, use

```lean
def roundedAt (p : Inputs) (b : ℕ) :=
  (p.blocks.take (11-b)).foldl (blockStep p.den p.front) ([(0,p.T0),(4,p.T4)],[])

theorem cut_read (p : Inputs) (b g i : ℕ) :
    PairLE (qat (p.vector b 0 g) i)
      (at0 ((lookup (p.roundedAt b).1 g).getD []) i)
```

This is suffix_read by definitional equality. Use its projections
as the two injection bounds at the first date. In History the
independent alternative has the following constructor.

```lean
def ExactSource.toCheck {k : Fin 3} {q : ℕ} {S : Source k q} {c : Case}
    (h : ExactSource S c) {f : Kernel}
    (ev : h.p.roundedValue = some (f k q c (previous k q c))) :
    SourceCheck S c f
```

Take the fields h, recur_of_value ev and ev in that order, unfolding
Inputs.roundedValue as needed. In particular a successful evaluation
cannot require a second independent proof of the rounding inequality.
A rejected evaluation gives no such result. Even an accepted one
still needs an ExactSource.
