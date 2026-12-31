# Terminal sums with a common scale

Use TerminalScale2752 and the factor list at 15986510b. In Reuse.Later.Six
with Paired.Duty.RefinedGate open, keep the original continuation dot
product. In particular its inputs still include the width, date and flag.

```lean
def cleanLine (u b q k y : ℕ) (F : CountFee) (h : Bool) (n : ℕ) :=
  if k+n ≤ q then
    4096^(q-n) * (16*radix b)^(q-(k+n)) *
      sumTo (fun e => triangle (peakFactors (q-k) y) e (n-e) *
        dot u b k n e h true F) (n+1)
  else 0

theorem normalized_word (u b q k y n e : ℕ) (hy : y ≤ q-k)
    (hn : n ≤ q) (he : e ≤ n) :
    incomingWord u b q (peakWindow q k y) (lane q n e) =
      (den u b / 4096)^n * triangle (peakFactors (q-k) y) e (n-e)

theorem normalized_scale (u b q n : ℕ) (hn : n ≤ q) :
    (den u b)^(q-n) * (den u b / 4096)^n =
      4096^(q-n) * (den u b / 4096)^q

theorem normalized_line (u b q k y : ℕ) (F : CountFee) (h : Bool)
    (n : ℕ) (hy : y ≤ q-k) :
    lineCost u b q (peakWindow q k y) h true
      (incomingWord u b q (peakWindow q k y)) F n =
      (den u b / 4096)^q * cleanLine u b q k y F h n

theorem normalized_run (u b q k y : ℕ) (F : CountFee) (h : Bool)
    (hy : y ≤ q-k) :
    countRun u b q F h (peakWindow q k y) =
      (den u b / 4096)^q * sumTo (cleanLine u b q k y F h) (q+1)
```

Read the lane using arrivalRead then peak_weighted. The list length
is q−k ≤ q by peakFactors_length. Apply weighted_coeff with e ≤ n ≤ q
and use e+(n−e)=n. For the scale, each branch of den is a multiple of
4096. Write den = 4096d, distribute the power and add exponents using
(q−n)+n=q. This works even at d=0. For a live line, k+n ≤ q implies
n ≤ q. Replace each word inside sumTo using the range bound e < n+1.
Distribute the outer factors, commute the common d^n beside den^(q−n)
and apply normalized_scale. Inactive lines vanish on both sides. Sum
over n, pulling out the common d^q. There is no extra price.

## Sharing across slot counts

For s slots, use the two peak lists with y = min(s,1) and min(s,2).
Start at 1 and extend by (8,8) for s=1. For s ≥ 2 both products extend
the first product for s−1. The first appends (8,2) at s=2, (4,2) at
s=3 and (2,2) thereafter, by the Z badge formula. The second appends
(0,4) by the Y badge formula. Order is immaterial by commutativity.
This takes eleven extensions for the entire table up to six slots.

Run `python3 -I -B docs/reduction/scripts/TerminalNormalized2752.py`.
It checks all 8,976 scaled coefficients at q=3 through 6, all three
widths and eight dates against the direct tagged products. The twelve
triangles need 164 natural entries of maximum 23,520. These are counts
for a shared implementation. Direct recursive evaluation of triangle
does not guarantee sharing. No kernel timing or byte saving is claimed.
