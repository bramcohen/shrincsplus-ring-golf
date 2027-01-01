# Two parity products for a FullLow dot

W21.69 replaces the innermost sums in RadiusRebuild2752 and
the remaining exact branches of W21.68. Keep both rounded
and exact answers, including k = 0. No continuation changes.

## Read the packed row once

In FullLowBuild at 315d20a4c the loop already forms a natural z
before unpackRowToBank. Store one natural per (shape,k,m) at
triRank28 k m, or k for shape 0 and m = 0. Depth nine suffices
for indices through 434, depth five for shape 0. As before set
the other m at shape 0 to zero. Define fullLow at an in-range i
by digit extraction from the packed value, keeping every guard.
Retain checkCenterRow768, including lift768 and bounded768, or
the equivalent proofs of W21.65 and W21.66. Thus changing the
generator has no mathematical effect on the public template
proof. For row operations use the packed value modulo R^(n+1)
where R = 2^768 and n = k+m. This truncation is important since
the test against lifted digits would not detect a change to an
unused higher digit. Division with remainder, inducting on n+1,
identifies the truncated value with the sum of the extracted
digits times the corresponding powers of R.

## Dot identity

The following stand-alone statements use Mathlib and open
BigOperators. The mask has fifteen digits equal to R−1 with
one zero digit between consecutive nonzero digits.

~~~lean
def packRow (n : ℕ) (a : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n+1), a i * (2^768 : ℕ)^i

def stripe (p x : ℕ) : ℕ :=
  (x >>> (768*p)) &&&
    (∑ i ∈ Finset.range 15, ((2^768 : ℕ)-1) * (2^1536 : ℕ)^i)

def parityProduct (n x y : ℕ) : ℕ :=
  if n % 2 = 0 then stripe 0 x * stripe 0 y +
    (stripe 1 x * stripe 1 y) * 2^1536
  else stripe 0 x * stripe 1 y + stripe 1 x * stripe 0 y

theorem parity_dot (n : ℕ) (hn : n ≤ 28) (a t : ℕ → ℕ)
    (ha : ∀ i ≤ n, a i < 2^768) (ht : ∀ i ≤ n, t i < 2^752) :
    (parityProduct n (packRow n a) (packRow n (fun j => t (n-j))) /
      (2^1536 : ℕ)^(n/2)) % 2^1536 =
      ∑ i ∈ Finset.range (n+1), a i * t i
~~~

Write B = R². For each bit at offset 768·j+h with h < 768,
the bit of packRow is bit h of digit j (zero beyond n) by
successive reduction modulo R and division by R. Right shift
translates j by p. The mask retains exactly even j below 30,
so stripe p contains precisely the digits at 2i+p in base B
for p in {0,1}. Extensionality on bits proves the extraction.

Expand the two products. For each pair of digit indices i,j
with i+j of the same parity as n, the product contributes
a i · t (n−j) to coefficient (i+j)/2 in base B. Odd plus odd
requires the extra factor B. Mixed pairs require no shift.
The two products have disjoint index pairs. For a fixed sum
and each i there is at most one j. Every coefficient is thus
less than 29 · 2^768 · 2^752 < B, counting both products
together. Division and remainder at n/2 select i+j = n
exactly, since parity is already fixed. Substitution proves
the conclusion. The case n = 0 uses one even digit.

For each fixed cell, block and n form the reverse word once
with t i = T (b+1) i · 12321^(n−i) · 10000^i. Check the
weight bound before packing. A sufficient check is T (b+1) i
below 2^360 since both bases are below 2^14 and n ≤ 28.
Apply parity_dot to every needed split of n. The result is
the exact dot in rounded. For survivorTotals multiply it by
(32768·r·10000)^(q−n) as proved in ReaderRadBill2752.
Keep shape 0 positive m zero and the same denominator.

## Replay and price

~~~sh
python3 -I -B docs/reduction/scripts/ReaderParityDot2752.py < docs/reduction/scripts/ReaderSelector2752.py > "$scratch/parity.py"
python3 -I -B "$scratch/parity.py"
~~~

Generated script digest
7f17c2b2e737b9a5a32c9773f7cd7661e3a51042f5d5120c2e1336b3edef0161.
On the 33 cells of W21.67, 5336 reverse vectors with 57405
entries served 33759 low and 17473 high products, covering
754697 direct summands. The replay checked the actual t bounds.
The maximum weight took 610 bits and the largest combined
product took 40952 bits. Every extracted value times the
padding factor agreed with the direct computation. All exact
bills kept the W21.67 digest.

Allow 26000 B for the bank changes, masks, dot identity and
integration. Treat the extra k = 0 scalar pass (4735 rows,
50631 summands) as direct and unchanged if it cannot share
the radius pass. Exclude the 24528 direct summands at u = 32,
b = 4, k ≤ 8 already shareable under ScalarSuffix. This count
is the sum of k+m+1 for q from 12 to 25, k from 0 to 8 and
m from 0 to q−k. Still charge all 51232 packed operations.
At 300 microseconds per old summand and per new vector entry,
and 1.5 milliseconds per pair of products including lookup
and extraction, the balance is 124.98 CPU seconds saved.
Reserve 44.98 s for the changed checks and assembly, giving
−80 CPU seconds at 0 μG. This requires reuse of each reverse
vector across its splits. Without any displacement the full
new work costs 139.05 s to rounding. Pilot generation, banking
and kernel reduction together before taking any credit.
