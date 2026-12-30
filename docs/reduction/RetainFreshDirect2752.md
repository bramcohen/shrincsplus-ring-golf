# A closed form for fresh words with a uniform oldest tail

## Approach and estimate

The fresh-word calculation packs the occupancy at fixed k,x,y and
the two younger tags into pairs of 192-bit digits indexed by the
oldest count z. Replace each digit read directly by the occupancy
modulo 2^192. On the first step and whenever k+x exceeds nine on
later steps, the tail from z = 1 onward is uniform. Use a difference
of powers for that tail, keeping the initial digit independent.

For each k+x+y ≤ q there are (1+min(x,1))(1+min(y,1)) choices of
younger tags. Write n = q−k−x−y. The store requests 2(n+1) entries
at each of six steps. Drop one unused entry per step and 2n tail
reads on the first step and on the other five steps when k+x > 9.
This leaves 4,396 of 6,384 entries at q = 6 and 580,564 of 1,515,540
at q = 28. The count includes the first digit even when the entire
row is constant. It excludes the one common old value per uniform
tail. The script scripts/RetainFreshDirect2752.py checks these counts
and the geometric identity on 360 examples at the actual digit
widths, including a maximal tail digit and n = 0.

## Proof

For R = 2^192 write a store with at least one pair as
a + R(b + R V), where a,b < R are the two reduced entries.
Taking remainder modulo R recovers a. Division by R followed by
remainder recovers b. Division by R² recovers V. Induction on z,
using the last identity to remove the leading pair, proves the
claimed sample rule for z less than the stored length and t = 0,1.
Thus the initial digit is W(0,0) modulo R. The pair W(z,0),W(z,1)
modulo R is read for 1 ≤ z ≤ n. The other initial digit never occurs.

At step one the root guard sets the state part to zero whenever
z > 0. At later steps clip sets it to zero when k+x > 9.
The remaining mass is old at k, independent of z and the tag.
Call its remainder c. Put A = slot(unit,unit,1),
B = slot(extra,extra,1), and D = slot(2 unit,unit,1), suppressing
the common load and bit width. By distributing multiplication
through the two shifts, slot(p,r,v) equals v times slot(p,r,1).
For a uniform tail the word before applying middle factors obeys

    F₀ = W(0,0) mod R
    Fⱼ₊₁ = B Fⱼ + Aʲ c (A+D).

Let G₀ = 0 and Gⱼ₊₁ = B Gⱼ + Aʲ. By induction
Fₙ = Bⁿ F₀ + Gₙ c (A+D). For A > B a second induction gives
(A−B)Gₙ + Bⁿ = Aⁿ. In the successor step multiply the previous
identity by B and add (A−B)Aⁿ. Thus the quotient
(Aⁿ−Bⁿ)/(A−B) is exact. For other parameters keep the recurrence
for G. The three widths at steps one through six all have A > B.
Leave the two middle factors unchanged, so equality holds before
any digit extraction. On nonuniform inputs use the same recurrence
with the two individual reduced entries at each step. Substitution
in the fresh list and induction over the ordinary passes preserve
the final score. The proof needs no occupancy evaluation.
