# One shrinking list for all scalar selector choices

W21.67 applies to the selectorBill version of ScalarV2 at
1430b5574 with ScalarSuffix2752 and ScalarWords2752 at ca401d022.
Keep survivorTotals, valT, the right hand side and the exact
choice of a single w for all survivor indices. Compute the
same list of bills in descending w order.

## Recurrence and invariant

In Uniform2754.ChainDetailed.Product take the following proposed
definitions and exact statements.

~~~lean
def narrow (p d : ℕ) (xs : List ℕ) : List ℕ :=
  List.zipWith (fun x y => d*x + p*y) xs xs.tail

def shrink (p d : ℕ) (F : List ℕ) : ℕ → List ℕ
  | 0 => F
  | r+1 => narrow p d (shrink p d F r)

theorem shrink_get (p d N r i : ℕ) (F : List ℕ)
    (hF : F.length = N+1) (hi : i+r ≤ N) :
    (shrink p d F r).getD i 0 =
      Uniform2754.Small.Packed.totalN (fun j =>
        fastChoose r j * p^j * d^(r-j) * F.getD (i+j) 0) (r+1)

def charge (d r w : ℕ) (Z : List ℕ) : ℕ :=
  (100*d)^w * 111^r *
    Uniform2754.Small.Packed.totalN (fun i =>
      fastChoose w i * 4^i * Z.getD i 0) (w+1)

theorem charge_eq (p d N w : ℕ) (F : List ℕ)
    (hF : F.length = N+1) (hw : w ≤ N) :
    charge d (N-w) w (shrink p d F (N-w)) =
      selectorBill p d N w F
~~~

For r ≤ N the list has length N+1−r by induction, because
tail shortens a nonempty list by one and zipWith takes the
shorter length. At r+1 with i+r+1 ≤ N both positions i and
i+1 exist at r. Indexing narrow gives d times the first plus
p times the second, by induction on i and cases on the list.
For shrink_get the base is the single term j = 0. Expand both
induction hypotheses and translate the second index j to j+1.
At j = 0 only d times the first contributes, giving d^(r+1).
At j = r+1 only p times the second contributes, giving p^(r+1).
At 1 ≤ j ≤ r factor p^j d^(r+1−j) F[i+j] and apply Pascal to
choose r j + choose r (j−1), using fastChoose_eq_choose.
The interior is empty when r = 0. There is no division and
the argument includes p = 0, d = 0 and zero exponents.

For charge_eq put r = N−w. For every i ≤ w, i+r ≤ N.
Insert shrink_get and distribute the outer factors into both
sums. Use (100*d)^w = d^w * 100^w. Each term is exactly
selPairInt p d N w i j times F[i+j]. All indexing hypotheses
hold for survivorTotals by the length of List.ofFn.

Use a single recursive check with parameters r,w,Z starting
at 0,N,F. Require the charge at most the old limit. At w = 0
return this comparison alone. At w = t+1 conjoin it with the
check at r+1,t,narrow p d Z. Under r+w = N and Z = shrink p d F r,
induction on w and charge_eq identify this Boolean being true
with every original comparison for indices 0 through w.
At the root apply List.all_eq_true. This preserves both directions
of checkRowStep. Rebuilding shrink separately for each w would
lose the work bound. The descending scan must pass Z along.

## Replay and price

Run python3 -I -B docs/reduction/scripts/ReaderSelector2752.py.
Rebuild the survivor coefficients using CandidateProductRows
and parse the valT trees at 6263f64d0, including the split Table
files at loads at least 22. For b = 0 use d = u−1, because
reducing the zero rate to 0/1 changes the unnormalized bill.
The 19 width-16 cells cover all eleven blocks. The 14 paired
width-32 cells cover blocks 0 through 4 by ScalarSuffix2752.
All 57405 comparisons over 5336 rows passed. The two integer
bills agreed before comparison in every case, with maximum
bit length 1646. The report digest in script order is
3d9c0ca60c80157ba171049ff267605f323ecee1f2830e98b952ba54345e9fa4.

Per row the old number of pair terms is choose (N+3) 3 by
counting nonnegative quadruples of sum N, namely i,w−i,j,N−w−j.
There are now (N+1)(N+2)/2 dot terms and N(N+1)/2 narrow steps.
Over these cells 2891669 pair terms become 452600 dot terms
and 395195 narrow steps. Charge 18000 B for the proof and
scan, 0 μG. With 100 microseconds per old term and per new dot
or step, gross displacement is 204.3874 CPU seconds. Reserve
54.3874 seconds for wiring and list handling, giving −150 CPU
seconds as a sensitivity only. At zero displacement the reserve
is a cost. Preserve the existing launch count and remeasure
against the current selectorBill route. The old pMax timings
are not a baseline for this delta.
