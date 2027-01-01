# Exact Ordered prices with saturated badge counts

[ShapeBook](../../src/Uniform2754ChainOrderedProofNativeShapeBook.lean)
already combines ages two and three at the last invoice. Keep that
optimization and cap the number of paid badges at the size of each
strip. This also erases the outgoing badge on an empty new strip.
In Single.Prefix.Mixed.Kernel.Memo with the opens of ShapeBook use

```lean
structure StripKey where
  newSize : ℕ
  live : ℕ
  young : ℕ
  old : ℕ
  first : ℕ
  second : ℕ
  third : ℕ
  deriving DecidableEq

def compactKey (n : ℕ) (w : Window) (o : Bool) (a c : ℕ) : StripKey :=
  let z := min (w.y+w.z) (n-w.x-max a c)
  ⟨a-c,c,w.x,z,min (a-c) (if o then 1 else 0),
   min w.x (badges w.tx),min z (badges w.ty + badges w.tz)⟩

def expandKey (f : Census.Group → Census.Tick) (n : ℕ) (k : StripKey) :=
  strip f 0 k.newSize k.first ++
    (strip f 1 k.young k.second ++
      (strip f 2 k.old k.third ++
        List.replicate (n-k.young-(k.newSize+k.live)-k.old) (f (4,1)))) ++
    List.replicate k.live (f (5,1))

theorem strip_cap (f : Census.Group → Census.Tick) (i d k : ℕ) :
    strip f i d (min d k) = strip f i d k
theorem expand_shape (f : Census.Group → Census.Tick) (n : ℕ) (w : Window)
    (o : Bool) (a c : ℕ) :
    expandKey f n (compactKey n w o a c) = Invoice.shape f n w o a c
theorem compact_price {n : ℕ} {w v : Window} {o r : Bool} {a c d e : ℕ}
    (p : Fin 44) (h : compactKey n w o a c = compactKey n v r d e) :
    ready n p n w o a c = ready n p n v r d e
```

Unfold strip. The two repetition counts are unchanged since
min d (min d k) = min d k and d−min d k = d−k. Unfold expandKey,
compactKey and shape, apply strip_cap three times and rewrite
a−c+c = max a c by omega. In compact_price apply congrArg to h
with the projection young + (newSize + live) for the guard.
For every f rewrite both shape expressions backwards by expand_shape,
then use h. Unfold ready, use if_congr and sum_congr and rewrite
gated with Invoice.emitEq on both sides. Both picks and readAt
now see literally equal lists, even for a < c, and the gate outside
the guard stays zero. This last proof needs no certificate hypothesis.

Replace the Book.fine index by StripKey, retaining the Item.checked
field and recomputing the representative key at the hit test. On
a hit compose compact_price with checked, otherwise use reflexivity
as in bookedEq. Thus the original Cert.fineBill continues to supply
physical dominance at 0 additional μG. This equality concerns only
the invoice. For example y=1,z=0 and y=0,z=1 with the same badges
can have identical keys and different fullStep successors.

## Domain counts

[ChainOrdered2752.py](scripts/ChainOrdered2752.py) counts keys for
nonnegative counts with x+y+z ≤ n, badges only on occupied ages,
either outgoing bit, and x+max a c ≤ n. For fixed x,a,c let
R=n−x−max a c. For a clipped old size z' < R the original total
must be z'. At z'=R it may be as large as n−x. Thus zero through
min(2,that total) combined badges occur. After saturation this
becomes zero through min(2,z'). For c>a use a=c as representative
without changing the key. For a=c only zero new badges survive.
Direct enumeration checks the counts for n=0 through 8.

Across n=3 through 28 the original key has 4,228,328 possibilities,
or 2,293,824 with c≤a imposed. The new key has 2,067,338 on either
domain. At n=7 these counts are 4,016, 2,478 and 1,709. No reachability,
cache hit rate, speed or source savings are inferred. The 26 lines give
n and those three counts with SHA-256
`06b1ef3d115f2358b57143472f71b5ff6bd5b1ae0fae5074d45237192e2cdd95`.
