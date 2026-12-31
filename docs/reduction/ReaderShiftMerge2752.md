# Merge quota shifts after grouping at stage three

W21.79 modifies only stage j=3 of W21.64 at 57a9862d1. Keep
the original pay, flat terms, empty tests, intervals and all
address and metadata checks. After Fuse group the remaining
terms by bundle key, ignoring shift, preserving order of first
occurrence. Sum the weights separately at shifts s=0,1,2,3.
Use the whole four-weight vector in the prefix tag along
with the old key. Keep the 32-offer cuts. The retained state
now consists of a top word and a panel word. The fold proof
prefix_resume still applies to this pair.

## Carry proof

For D splits let A(g,t) be the top at bundle g and split t.
Let H(g,t,l) be its unshifted 51 lanes including the broadcast
flat contribution within the bundle. By PC each lane is ≤ A
and A < 2^133. Put R=2^142. The following stand-alone statements
use natural numbers and open scoped BigOperators.

~~~lean
def shiftProduct (G D : ℕ) (w : ℕ → ℕ → ℕ)
    (H : ℕ → ℕ → ℕ → ℕ) : ℕ :=
  ∑ g ∈ Finset.range G,
    (∑ s ∈ Finset.range 4, w g s * (2^142)^(3-s)) *
    (∑ t ∈ Finset.range D, ∑ l ∈ Finset.range 51,
      H g t l * (2^142)^(54*t+l))

theorem shiftProduct_read (G D : ℕ) (w A : ℕ → ℕ → ℕ)
    (H : ℕ → ℕ → ℕ → ℕ)
    (dom : ∀ g < G, ∀ t < D, ∀ l < 51, H g t l ≤ A g t)
    (top : ∀ t < D, (∑ g ∈ Finset.range G, ∑ s ∈ Finset.range 4,
      w g s * A g t) < 2^142)
    (t r : ℕ) (ht : t < D) (hr : r < 48) :
    shiftProduct G D w H / (2^142)^(54*t+3+r) % (2^142) =
      ∑ g ∈ Finset.range G, ∑ s ∈ Finset.range 4, w g s * H g t (r+s)
~~~

First recover the premise top independently. Form a separate
sum over g of (Σs w g s) times the top vector packed at stride
R². Every formal coefficient is bounded by the PC check
pay + 2^135 Σweights < R² even with all omitted terms restored.
Read the exact coefficient at t by strideDigit with b=284.
Add pay and the compact constant contribution outside the word
and require the result plus 2^68 to be strictly below R. This
implies top by nonnegativity, before reading any panel digit.

Expand shiftProduct by distribution and pow_add. A summand goes
to exponent 54t+l+(3−s). Since 0≤l≤50 and 0≤s≤3, division
of the exponent by 54 recovers t, including at both ends.
Group by exponent below 54D by summing each summand against
the indicator of its exponent and swapping finite sums. At any
fixed exponent and g,s there is at most one compatible l.
Hence even the unused digits are bounded by the top at that
split. Apply strideDigit with b=142. For exponent 54t+3+r
the unique l is r+s ≤ 50. This proves shiftProduct_read.
Add pay and the compact constant to every selected digit.
The strict scalar check and dom still bound every rounded lane
as required by ReaderStride2752. There is no change to the
root or the μG quote.

The separate top pass is essential to this argument. Integer
comparison of two packed panels would only compare the first
different digit from the high end. The lane premise dom must
come from the PC nonnegative coefficient proof.

## Replay and incremental price

Use the 32-offer prefix script and report of ReaderPrefix2752.

~~~sh
python3 -I -B docs/reduction/scripts/ReaderShiftMerge2752.py < "$scratch/prefix.py" > "$scratch/merged.py"
python3 -I -B "$scratch/merged.py" "$rows"
python3 -I -B docs/reduction/scripts/ReaderShiftMergeCuts2752.py
~~~

Generated program SHA-256
9b509bb06a3269b56e863d0a1e3e4e1db5feef374fd89b60c17e1eb0bdabe22b,
report SHA-256 with LF
ec8ff9d11a75be1347d6b7002abc53eeb0cc8428215ea7ab246208aa4aafc91d.
All 33 computed rows and separate targets match, giving the
original 84-row totals 28079.496725589, 9623.986783155 and
7034.283003746 μG. The original 447623 nonconstant terms at
stage three required 395551 steps after prefix reuse. The
new list has 174263 terms with 19107 prefix hits, leaving
155156 paired steps over 343900 splits. All other stages
still need 362913 nonconstant steps.

Use the W21.64 marginal price 3135.40/1324128 CPU seconds
per executed step. At twice this price for each new pair
of products the saving is 201.837255 seconds. Reserve
51.837255 seconds for grouping, checks and assembly. Model
−150 CPU seconds for +24000 B at zero μG. No launch credit.
Before the reserve the break-even ratio is 2.549376.
The original weights fit 36 bits. The new polynomial
multipliers occupy 1162057 limbs of 64 bits in total, about
7.49 per step. A cost proportional to limb products alone
could lose substantially. Measure the full stage at the
existing cuts, including peak memory and replay, before
counting this sensitivity.
