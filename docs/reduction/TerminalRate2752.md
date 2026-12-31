# Direct coefficients for the Terminal matrix

[TerminalRow](TerminalRow2752.md) gives an extensional specification.
At 2f0a9998a in Reuse.Later.Six, open Paired and Finset. The following
coefficient needs no evaluation on unit vectors.

```lean
def exitRate (u b k n e : ℕ) (i j : Bool) (t : Bool × ℕ) :=
  if t.2 ≤ k+n then rate u b k n e i j t.2 t.1 else 0

theorem dot_unit (u b k n e : ℕ) (i j : Bool) (t : Bool × ℕ) :
    dot u b k n e i j (unitFee t) = exitRate u b k n e i j t

def rateRow (u b q : ℕ) (h : Bool) (w : Window) (t : Bool × ℕ) :=
  ∑ n ∈ range (q+1),
    if w.k+w.x+n ≤ q then
      (den u b)^(q-n) * (16*radix b)^(q-(w.k+n)) *
        ∑ e ∈ range (n+1),
          incomingWord u b q w (lane q n e) * exitRate u b w.k n e h true t
    else 0

theorem rateRow_eq (u b q : ℕ) (h : Bool) (w : Window) (t : Bool × ℕ) :
    terminalRow u b q h w t = rateRow u b q h w t

theorem countRun_rateRow (u b q : ℕ) (F : CountFee) (h : Bool) (w : Window) :
    countRun u b q F h w =
      ∑ t ∈ exits q, rateRow u b q h w t * F t.1 t.2
```

For dot_unit split t into (a,r). At each s in range (k+n+1) the
two flag terms reduce to a single indicator s = r times the rate
at (a,r). Indeed when s differs both terms vanish, and at s = r
the two cases of a select exactly one term. Summing this indicator
returns that rate if r ≤ k+n, zero otherwise. Unfold countRun and
lineCost on the basis vector. Replace each dot by dot_unit and
convert sumTo to range sums to obtain rateRow_eq. Substitute it in
terminalRow_eq to conclude countRun_rateRow.

Within a fixed n,e the prefactor and incomingWord are shared over
all s and both flags. Conversely exitRate is independent of q and
all window data except k. This separates the two tables while
retaining both the load dependence of the arrival and the post-thinning
support test. The zero case matters even on legal exits s ≤ q when
k+n < s. This derivation assumes no reuse across different values of k.
