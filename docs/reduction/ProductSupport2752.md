# Projecting Product successors and recovering each ranked state

Use Uniform2752FinalPProductStore and open Uniform2754.ChainCompact.Mix
and Uniform2754.ChainDetailed.Product. The stored rows are a superset
of the records needed from the roots. A check over a smaller set must
show closure under *all* successor reads, including synthetic endpoints.
For each read keep the actual exit counts a and b from the edge, with t
activations from the free and older pool and l from the fresh pool.

```lean
def child (s : State) (t l a b w : Nat) : State :=
  ⟨s.k+t+l-a-b, s.y+b, a, s.x, w⟩

def room (q : Nat) (s : State) (t l : Nat) :=
  min q 9 - s.k - s.x - s.y - (t+l)

def endpoint (q j : Nat) (s : State) (t l w : Nat) : Prop :=
  if 3 ≤ j ∧ j ≤ 9 then w = 0 ∨ w = room q s t l
  else w = s.h - l

theorem room_le (q : Nat) (s : State) (t l : Nat)
    (fresh : l ≤ s.h) (cap : s.k+s.x+s.y+s.h+t ≤ min q 9) :
    s.h-l ≤ room q s t l

theorem projected (q j : Nat) (s : State) (t l a b w : Nat)
    (parent : Supported q j s) (step : j < 11)
    (fresh : l ≤ s.h) (cap : s.k+s.x+s.y+s.h+t ≤ min q 9)
    (live : s.k+t+l ≤ 8) (exit : a+b ≤ s.k+t+l)
    (hw : endpoint q j s t l w) :
    Supported q (j+1) (child s t l a b w)
```

The free-pool bound t ≤ q−k−x−y−h plus the retained cap of nine
give cap. The test m ≤ 4 is needed for the tariff, but unused for
support. Subtract l from h in cap to get room_le. Therefore either
endpoint fits, and when the original remainder is zero or fills the
room the singleton chord satisfies endpoint too. Since a+b ≤ k+t+l,
the first four child coordinates sum to k+x+y+t+l independently of
a,b. Adding w stays below the cap. The new center count is at most
eight. For j=0 the parent has x=h=0, giving new h=w=0. For j=1
the parent has h=0 so the child has w=0. For j=2,10 the child
allows every w within the cap. All remaining j require exactly the
endpoint disjunction by the four-coordinate sum. No assertion that
a substituted endpoint is physically realized is used.

## Rank

Mix.rank_lt bounds addresses. The converse uniqueness fact permits
one row per address without assuming a perfect hash. Use these statements.

```lean
theorem digit_lt (d n a u : Nat) (ha : a ≤ n)
    (hu : u < (n-a+d).choose d) :
    skip (d+1) n a + u < (n+(d+1)).choose (d+1)

theorem digit_sep (d n a b u : Nat) (hab : a < b) (hb : b ≤ n)
    (hu : u < (n-a+d).choose d) :
    skip (d+1) n a + u < skip (d+1) n b

theorem digit_eq (d n a b u v : Nat) (ha : a ≤ n) (hb : b ≤ n)
    (hu : u < (n-a+d).choose d) (hv : v < (n-b+d).choose d)
    (he : skip (d+1) n a + u = skip (d+1) n b + v) :
    a = b ∧ u = v

theorem rank_unique (n : Nat) (s r : State)
    (hs : count s ≤ n) (hr : count r ≤ n) (he : rank n s = rank n r) :
    s = r
```

For digit_lt use skip_le and Pascal on (n−a+d+1 choose d+1).
For digit_sep the second summand in Pascal, (n−a+d choose d+1),
is at least (n−b+d+1 choose d+1) by a<b. Cancel using skip_le
for both a and b. Strict separation in either direction forces the
same digit, and cancellation gives the same remainder. Start with
w < (n−k−x−y−h+1 choose 1) and use digit_lt successively for
h,y,x to bound the three suffixes. Parenthesize rank to the right.
Apply digit_eq first with d=4 then 3,2,1 to recover k,x,y,h and
finally w. In particular this works on every Supported row at
n=min(q,9), independently of the lane and date. It addresses the
state table only. Bounds on the rank-word edge weights are separate.
