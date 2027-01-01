# Late needs the precision index in the fine lane

Use the actual [Sat recurrence](../../src/Uniform2754ChainLateProofSatRec.lean).
At b=1, n=10, j=s=6, w=(6,0,0,1,0,0,0), d=1 by depth.
Age one gives z'=4. Age two gives z'=0. Thus on the raw domain
identical counts and tags can point to different continuations.
With a page reading z this even changes next. This example tests a
universal projection and makes no claim of reachable support.

## Exact page transport

In Paired.Forest.Single.Prefix.Mixed.Kernel.Sat, import SatRec and
Uniform2754BlockFoldGeneric. Use fully qualified names for BlockFold
to avoid the enclosing Kernel name.

```lean
abbrev Cell := (Bool × ℕ × Window) ⊕ (Bool × ℕ)
def readPage (P : Page) : Cell → ℕ
  | .inl (i,d,w) => P.fine i d w
  | .inr (i,k) => P.pool i k
def restore (f : Cell → ℕ) : Page where
  fine i d w := f (.inl (i,d,w))
  pool i k := f (.inr (i,k))
def route (n b age : ℕ) (w : Window) (j : ℕ) (o : Bool) (a s : ℕ) : Cell :=
  if 10 < s then .inr (o,s) else
    let d := depth b age w j
    .inl (o,d,shift n age w j a s d)
theorem next_route (n b : ℕ) (Q : Page) (age : ℕ) (w : Window)
    (j : ℕ) (o : Bool) (a s : ℕ) :
    next n b Q age w j o a s = readPage Q (route n b age w j o a s)
theorem full_move (n b age : ℕ) (w : Window) (j a s : ℕ)
    (h : depth b age w j = 3) :
    shift n age w j a s (depth b age w j) = move w n j s (Badges.raise a)
def satBlock (u n : ℕ) (A : ℕ → Deck) (I : ℕ → Page) (t : ℕ)
    (f : Cell → ℕ) : Cell → ℕ :=
  let b := 10-t
  readPage (advance u b n (A b) (I b) (restore f))
theorem sat_fold (u n : ℕ) (A : ℕ → Deck) (I : ℕ → Page) (d : ℕ) :
    readPage (run u n A I d) =
      _root_.Uniform2754.BlockFold.foldVal (satBlock u n A I)
        (List.range (d+1)) (readPage zero)
```

Split the survivor test for next_route and unfold. Rewrite h and
reduce the two false tests for full_move. This is the capped shift
of the Terminal register, with a raised arriving tag. Depth two
instead carries x and tx and rounds z upward to a multiple of four
before capping. Depth one erases the middle bucket and uses the
age-dependent sum in the example. Keep each rounding and cap.

By cases on P and function eta, restore (readPage P) = P. For any
K, foldVal K (xs ++ [t]) f = K t (foldVal K xs f) by induction
on xs generalizing f. Use this with List.range_succ and induct on
d. At zero the single application is advance at b=10. At successor
use the induction hypothesis and restore/read cancellation. Specialize
to d=10 and read the left lane at (false,3,origin k) under the
unchanged binomial sum in result. This retains the injected pages,
both ceilings, the +12 pad, and the high difference. Extra cost
0 μG relative to Sat.result for all decks and inputs. This equality
does not assert monotonicity of a difference of two monotone maps,
or discharge the separate LateDirect physical invoice.
