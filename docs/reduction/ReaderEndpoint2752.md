# Certify a selector endpoint by adjacent comparisons

W21.76 uses the W21.67 selector at 1430b5574 and the W21.68
choice of input list H. All entries are natural numbers. Check
the following two implications in the Product namespace.

~~~lean
def olderPair (d x y : ℕ) : ℕ := 100*d*(x+4*y)
def otherPair (p d x y : ℕ) : ℕ := 111*(d*x+p*y)

theorem selector_last (p d N : ℕ) (H : List ℕ) (hlen : H.length = N+1)
    (h : ∀ i < N, otherPair p d (H.getD i 0) (H.getD (i+1) 0) ≤
      olderPair d (H.getD i 0) (H.getD (i+1) 0)) :
    ∀ w ≤ N, selectorBill p d N w H ≤ selectorBill p d N N H

theorem selector_first (p d N : ℕ) (H : List ℕ) (hlen : H.length = N+1)
    (h : ∀ i < N, olderPair d (H.getD i 0) (H.getD (i+1) 0) ≤
      otherPair p d (H.getD i 0) (H.getD (i+1) 0)) :
    ∀ w ≤ N, selectorBill p d N w H ≤ selectorBill p d N 0 H
~~~

Write T for the forward shift on sequences, extending H by
zero. Put A = 100d(I + 4T), B = 111(dI + pT). Expanding
A^w B^(N−w) H at zero gives exactly selectorBill by the two
binomial sums and fastChoose_eq_choose. Alternatively use
the Pascal induction of W21.67 twice. The operators commute
by distributing over the two consecutive entries. Fix w < N.
The bills at w and w+1 equal the same operator
A^w B^(N−1−w) at zero applied respectively to BH and AH.
Each factor preserves order and shortens the interval of
known comparisons by one, since the value at i only uses
indices i and i+1 with nonnegative weights. Starting with
the N comparisons leaves one after N−1 factors. Chain these
adjacent inequalities to the stated endpoint. At N=0 use
reflexivity. Neither strict positivity nor cancellation is
required.

With C(n,j) the ordinary binomial coefficient the direct costs are

    last  = (100d)^N Σ_{i=0}^N C(N,i) 4^i H[i]
    first = 111^N Σ_{i=0}^N C(N,i) p^i d^(N−i) H[i].

They follow by reducing the singleton sum in each case.
Use a proposed per-row direction or fallback tag. Verify the
indicated comparisons by a single zip of H with its tail and
test the selected cost. For fallback use W21.67 unchanged.
All three branches imply the same bound for every w. Use
rounded H for 1 ≤ k ≤ 8 with the W21.68 transport and exact
H otherwise. Keep the same common w across all indices.

## Why both endpoints alone fail

For p=d=1, N=2, H=[23,1,0] the bills in increasing w order
are 308025, 310800 and 310000. A limit of 310000 accepts
both endpoints and fails in the middle. In the actual hybrid
replay 196 rows have a strictly better interior maximum than
either endpoint, including q=11, u=16, b=10, k=1 with w=8.
This is a counterexample to endpoint maximization. The
original cell limits still pass.

## Reproduction and price

~~~sh
python3 -I -B docs/reduction/scripts/ReaderRadBill2752.py <docs/reduction/scripts/ReaderSelector2752.py |
  python3 -I -B docs/reduction/scripts/ReaderEndpoint2752.py > "$scratch/endpoint.py"
python3 -I -B "$scratch/endpoint.py"
~~~

Generated SHA-256
679cf0266411e39f0a266202977aee39647a4723a64511d374e97dc61b726f5f.
All 57405 original comparisons and the W21.67 digest agree.
The script checks the direction and direct cost against
every computed scan for the 345 last and 4459 first witnesses.
This includes trivial N=0 rows in last. Keep 532 fallback rows.

At N+1 input entries the W21.67 step and dot count is (N+1)^2.
Replace it by N+1 endpoint terms and N comparisons. Across
certified rows this removes 591518 terms and adds 42398
comparisons. At the same 100 microseconds per term and
comparison the gross saving is 54.912 seconds. Allow 14.912 s
for tag access, first-endpoint powers and integration, giving
−40 CPU seconds sensitivity, 0 μG and +16000 B for tags,
lemmas and adapters. No change to the number of launches.
Pilot the direct sums before relying on this model. The timing
baseline requires the W21.67 scan, not pMax.
