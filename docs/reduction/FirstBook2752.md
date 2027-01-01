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

## Source trial

Run `python3 -I -B docs/reduction/scripts/FirstBook2752.py` against the
original books on main. An optional fresh directory receives the
candidate modules importing Uniform2752FirstBookStream. Both streams
round-trip every scan code. The two-line report has SHA256
`3fd937f9d261d198127270d5c5c84d879a4a70d6be518e166e0378283f3087cb`.

| Loads | Heights | Old raw B | Proposed raw B | Old planned B |
|---|---:|---:|---:|---:|
| 4–28 | 17,126 | 141,875 | 42,438 | 98,669 |
| 29–45 | 24,539 | 191,903 | 45,527 | 138,888 |

Output hashes over basename, NUL, text, NUL in increasing load order are
`1a6fff07db941c5de53181f8b7e332f6dff84c27d927840bac1d0a95b6d54d5a`
and `b3cf3c36ffee8926aaebaa9e1e03a71682e75f8646b6a394930e4737bf78378c`.
Before the shared helper and integration costs this gives 811,457 B
in the [stage 5 scenario](InteriorDictionary2752.md) and 1,781,069 B
in stage 6, respectively 145,136 and 763,766 over target. The kernel
checks are outstanding. The scaled route also needs its own adapter.

## Adapter for the emitted arity

The script calls `stream q z u d word`. The recursive definition above
would instead take that word as the number of dates, leaving a function.
For example word zero would give the constant empty list function.
Rename that recursive definition and recursive call to `streamAux`.
Expose the following interface, including the missing date count.

```lean
def stream (q z u d word : Nat) := streamAux q z u d 44 word

theorem stream_book {q z u d : Nat} {xs : List (List Nat × List Nat)}
    (ok : good q z u d xs = true) : Book q z u d := witnessed ok
```

The general theorem specializes to the theorem above by substitution,
independently of how the proposals are evaluated. Every generated call
still checks the entire list. The correction leaves all output hashes
of FirstBook2752.py unchanged.
