# Retained front checks by packed sums and a one-pass shape test

Source 9b5586cc3, H group 4.1. Use the opens in
Uniform2752RetainedFrontMain. Preserve the rounded result separately
at every i, including the shift by min i CUT. There are two distinct
uses of packing. The existing 320-bit walk still requires its
width-zero guard. The new 325-bit addition is **after** rounding.

## Main table without searching sparse rows

~~~lean
def roundedRow (i P t : Nat) := termP i P (t / 21) (t % 21)

def rowCheck (i S P : Nat) (L : List (Nat × Nat)) : Bool :=
  decide (S < 2^320) &&
    (packR 325 (roundedRow i P) 168 == encW 325 L)

theorem packedMain (r : Nat) (caps : List Nat)
    (lit : Nat → List (Nat × Nat)) (tab : List Nat)
    (rows : ∀ i < 30, rowCheck i (partialW 0 29 r caps i)
      (partialW 320 29 r caps i) (lit i) = true)
    (sumEq : ((List.range 30).map fun i => encW 325 (lit i)).sum =
      packR 325 (fun t => tab.getD t 0) 168)
    (small : ∀ t < 168, tab.getD t 0 < 2^325)
    (h col : Nat) (hh : h < 8) (hc : col < 21) :
    mainH 29 r caps h col = tab.getD (21*h+col) 0
~~~

Write F i t for roundedRow i (partialW 320 29 r caps i) t.
For every active term put d = FAR·NEAR·T^i. It is positive.
The extracted numerator x is below 2^320 by Nat.mod_lt. Then
ceildiv x d ≤ x since x+d−1 < (x+1)d, using x ≤ xd. An inactive
term is zero. Hence every sum of these 30 fields is strictly below
30·2^320 < 2^325. This bound uses only the range of the extraction.

By List.map_congr_left and the second conjunct of rows, replace
each encW in sumEq by packR of F i. Apply packR_sum from
Uniform2752RetainedFrontWalk. Apply congrArg with fieldAt 325 at
t = 21*h+col, then use field on both sides, with the bound just
proved and small. This gives the equality of the rounded sum and
the desired entry of tab. Neither uniqueness nor a bound on the
indices or coefficients of the intermediate sparse witnesses is
needed. They disappear by substitution before any extraction.
The final table bound is required. For instance 2^325 in slot
zero and 1 in slot one can encode the same integer in separate
tables.

Unfold mainH and use 1 + min 29 33 = 30. For each i, divide
21*h+col by 21 to recover h and col. Use the first conjunct of
rows in partial_field exactly as in term_eq when min i CUT ≤ h.
In the other branch both terms vanish. This identifies the sum
with mainH. In particular there is no interchange of ceiling and
summation. Keep the 30 separate checks for memory isolation. If
the nested functions in packR are expensive, prove by induction
the equivalent increasing-index recurrence on (start,length)
with low field F i start followed by the rest times 2^325.

At MainR30 I parsed 30 lists with 1012 pairs. For one pass of
look over all 168 positions per list, distinct keys give 135039
pair visits, by summing k(k+1)/2 + (168−k)k. Both the old row
checks and the final tab check request that pass. The new row
checks and sumEq each use just 1012 encW contributions plus
fixed-length packing. Independently summing v shifted by 325j
over all literal pairs (j,v) gave exactly the same integer as
the 168 mainTab entries shifted by position. The largest mainTab
entry uses 203 bits. These are arithmetic cross-checks. The
per-row kernel decisions and partial_field remain mandatory.

## Row shape in FrontGaps

Encode the outer key (M,e) by 3M+e. Check M < 34 and e < 3,
and compare adjacent codes for strict increase. Transitivity
gives distinct codes, hence distinct pairs. There is no sorting
step. For each inner series scan its column keys with a mask
initially zero. At key j check j < 21 and the j-th bit clear,
then recurse with the mask OR 2^j. The sufficient invariant is

~~~lean
def fresh : Nat → List Nat → Bool
  | _, [] => true
  | a, j :: js => decide (j < 21) && !(a.testBit j) &&
      fresh (a ||| (1 <<< j)) js

theorem fresh_sound (a : Nat) (js : List Nat) (ok : fresh a js = true) :
    js.Nodup ∧ ∀ j ∈ js, j < 21 ∧ a.testBit j = false
~~~

Induct on js generalizing a. The recursive conclusion excludes
the head from the tail because its bit is now set. Every bit
clear after OR was already clear. Combine the head tests with
the recursive bounds. At zero this implies the two conditions
on each series in shapeOK. Use the implication once as a
parametric lemma to keep all existing shape consumers.

Across BinsData0 through BinsData33 I found 1584 outer keys and
156588 inner column occurrences. All outer code lists increase
strictly. Applying that assumption to inner series would be
wrong, with 22325 counterexamples. The comparison counts under
a pairwise implementation of Nodup are 50688 outer and 507200
inner, from summing k(k−1)/2. These counts omit reduction sharing.

## Separate trade flags

| H file | Direction | Δ μG | Δ CPU s | Δ source B | Risk |
|---|---|---:|---:|---:|---|
| RetainedFrontMainR30 | spend | 0 | −15 | +3600 | medium |
| RetainedFrontGaps | spend | 0 | −17 | +2900 | medium |

The user times are 113.56 and 134.58 s. Assume one quarter spent
on the affected checks, two thirds of that removed, and 4 and 5 s
respectively for the new proofs. No startup or system credit.
Measure these modules before applying either estimate. Repeated
big-integer shifts could outweigh the saved comparisons. These
are single historical samples, with no multiplication by rates
or replay count. Count once across G4.1 and the shared G2 front
inventory, and only when the corresponding proof remains.
