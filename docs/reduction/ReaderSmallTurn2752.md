# One change of sign in the SmallV differences

W19.31 applies only to the 1071 mixed rows left by W19.30.
Use its A,Q,f and C_w. Assume 0 < p ≤ 4q and 0 < q, and
take the original path whenever a guard fails. On the first
N positions form the signed sequence

    s(i) = 100q Af(i) − 111 Qf(i).

Work over integers in this proof, casting the naturals before
subtracting. A sequence is downward on a prefix if no negative
entry precedes a strictly positive entry there. Upward means
the negated sequence is downward. This convention permits
arbitrary zeros.

## A local propagation lemma

A transcription target using cell from ReaderSmallDiagonal2752
is the following.

```lean
def down (n : ℕ) (s : ℕ → ℤ) : Prop :=
  ∀ i j, i < j → j < n → s i < 0 → s j ≤ 0

def slope (p q N : ℕ) (f : ℕ → ℕ) (w : ℕ) : ℤ :=
  (↑(100*q*cell p q f (N-(w+1)) (w+1)) : ℤ) -
    (↑(111*cell p q f (N-w) w) : ℤ)

theorem slope_step (p q N : ℕ) (f : ℕ → ℕ) (w : ℕ)
    (hp : 0 < p) (hb : p ≤ 4*q) (hw : w+1 < N)
    (hd : down N (fun i =>
      (↑(100*q*mix 4 1 f i) : ℤ) - (↑(111*mix p q f i) : ℤ))) :
    slope p q N f w ≤ 0 → slope p q N f (w+1) ≤ 0
```

Applying either mix to a downward prefix of length r+1 gives
a downward prefix of length r. Indeed a negative output at i
has a negative input at i or i+1. A positive output at j>i
has a positive input at j or j+1. The former position cannot
exceed the latter, and equality would require both signs at
the same position. This proves preservation.

The difference determining the direction of consecutive exact
thresholds is

    Δ_w = 100q C_{w+1} − 111 C_w = (Q^(N−1−w) A^w s)(0).

This follows by linearity and commutation, and the direction
claim follows by cross multiplication as in W19.30. For
w+1<N take z=Q^(N−2−w) A^w s. Its first two entries x,y are
downward. Then Δ_w=qx+py and Δ_{w+1}=x+4y. If qx+py≤0 then
y≤0, since y>0 would imply x≥0 and p>0. Thus
q(x+4y) ≤ qx+py ≤ 0 and q>0 proves slope_step.
The same implication for negated differences holds when the
input is upward. Strict positivity of p matters here.

## Certificates

For a downward row supply an index r≤N. Check Δ_{r−1}>0 if
r>0 and Δ_r≤0 if r<N. The contrapositive of slope_step
propagates strict positivity backwards. Forward propagation
gives nonpositivity after r. Thus the exact maximum occurs
at r and rounding up preserves it. Check the original price
inequality just there. These tests need at most three selected
limbs, with the central one shared. A hint can be computed
during generation by locating the first nonpositive difference
or using N if none exists. Do not use a rounded tie as evidence
of a zero slope. A failed hint can fall back to full checking.

For an upward row apply the lemma to the negated sequence.
After any nonnegative difference all subsequent differences
are nonnegative. The thresholds first decrease and then do
not decrease, so their maximum is attained at zero or N.
Test both endpoints without a hint. Verify the input sign
condition in a single pass, remembering whether a strict sign
has been seen and rejecting the forbidden later sign. Keep
all growth and field checks. Recover the original comparisons
by cell_limb. No ordering is assumed for the remaining rows.

## Pilot and price

Run scripts/ReaderSmallDiagonal2752.py at the same 315d20a4c
inputs. The pilot uses all exact limbs to generate the peak
hints and verify the propagation and the rounded maxima.

| Mixed input signs after dropping zeros | Rows | Further expressions saved |
|---|---:|---:|
| Positive then negative | 687 | 8543 |
| Negative then positive | 224 | 4750 |
| Positive, negative, positive | 160 | 0 |

This saves 13293 additional expressions in checking after
W19.30, leaving 12903 of the original 80892 positive-date
expressions. Allow +16000 B incremental including the hint
stream (687 indices at five bits each before encoding),
0 μG and zero CPU credit pending a queued pilot. Risk is
high due to proof and sign classification costs. Exclude the
same rows from other strategies such as the packed schedule.
