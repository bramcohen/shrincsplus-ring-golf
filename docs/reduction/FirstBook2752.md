# One height stream for Interior and LargeFirst

In Wave.Cyclic use the exact same words u and d as before. Each scan
for q = 4 through 45 uses singleton descent. Its head encodes the
current n and a height h by 16n+h. Hence only h needs storage.
Use little-endian nibbles. For each date consume the first scan
before the second, then pass the remaining word to the next date.

```lean
def steps (n len word : Nat) : List Nat :=
  (List.range len).map fun i => 16*(n-i) + (word >>> (4*i)) % 16

def stream (q z u d : Nat) : Nat → Nat → List (List Nat × List Nat)
  | 0, _ => []
  | m+1, word =>
    let t := 44-m
    let n := min (min 2049 (reach z t)) (reach d (t+1))
    let v := reach u t
    let a := n-v
    let b := v-(reach d t-q)
    (steps n a word, steps v b (word >>> (4*a))) ::
      stream q z u d m (word >>> (4*(a+b)))

theorem stream_book {q z u d word : Nat}
    (ok : good q z u d (stream q z u d 44 word) = true) : Book q z u d
```

At recursive argument m+1 the first date is 44−m. Thus a call at
44 visits 1 through 44. At offset i the high field is n−i, so the
recursive bound in scan becomes n−i−1. After n−v positive steps it
is v. If n ≤ v the first list is empty and the stop test already
holds. Apply the same reasoning with v and reach d t−q to the second
list. No lower bound on d is inferred from truncated subtraction.
Keep the separate q ≤ reach d t check. The theorem follows directly
by witnessed. Bad heights or missing data must still pass good.

Use cap28 through load 28, then cap at the actual load. Keep valid,
bookCaps_caps, checkWindows, the original K and C and all contact and
spill obligations. Prices and integer rounding remain unchanged.
For validating the proposal generator compare all 44 list pairs at
all 42 loads, including empty scans and both ends of each date range.
