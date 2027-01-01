# One sum equality certifies all 21 column words

W21.108 applies to the positions-only W17.BP2 option
at b633c6274, including the W21.107 directory. Keep every
goodE proposition. Change the way the proof is produced.
Use the namespace of Uniform2752InteriorBandSieveBinsTab
at 3ebc95883 with its original opens. For one i,M,e let
W c = rowN i M e c. Rows at the supplied key list lows
and, at each low, selected columns with their field values.

~~~lean
def lowBudget (R : List (Nat × List (Nat × Nat))) : Nat :=
  ((R.map fun x => (x.2.map Prod.snd).sum * 2^(288*x.1))).sum

def rowBudget (W : Nat → Nat) : Nat :=
  ((List.range 21).map W).sum

theorem balance_columns (W : Nat → Nat)
    (R : List (Nat × List (Nat × Nat)))
    (hdesc : Desc 129 (R.map fun x => (x.1,0)) = true)
    (huniq : ∀ x ∈ R, (x.2.map Prod.fst).Nodup)
    (hfield : ∀ x ∈ R, ∀ y ∈ x.2,
      y.1 < 21 ∧ y.2 = fieldAt 288 (W y.1) x.1)
    (hsum : lowBudget R = rowBudget W)
    (c : Nat) (hc : c < 21) :
    Desc 129 (colRow R c) = true ∧
      (colRow R c).all (fun y => decide (y.2 < 2^288)) = true ∧
      W c = encW 288 (colRow R c)
~~~

## Column dominance

Write B = 2^288. The index of each pair in colRow is
unchanged by projecting a column. Therefore hdesc implies
the first conjunct by induction on R. For low l, look c
in the attached list returns either zero or the digit
fieldAt 288 (W c) l by induction on that list and hfield.
This proves the second conjunct by the remainder bound.

Let E c = encW 288 (colRow R c). It is the sum of the
selected digits times B^l with absent columns contributing
zero. By hdesc each l occurs at most once and lies below
129. Thus E c is bounded by the sum of all 129 digits of
W c at their original weights. This latter sum equals
W c % B^129 by induction on the number of digits, splitting
off the low digit and using the quotient W c / B for the
remaining digits. In particular E c ≤ W c without any
assumption on the high bits of W c.

## Total equality

For each series xs, sum look c xs over c < 21. The
result is the sum of the second components in xs. Indeed
for a head (d,v), huniq excludes d in the tail and the
tail lookup at d is zero. The head adds exactly v to the
sum because d < 21. This proves the identity by induction.
Multiplying by B^l and interchanging the two finite sums
now gives sum E = lowBudget R. Hence hsum gives sum E =
sum W. Since all 21 differences W c − E c are nonnegative
and sum to zero, each vanishes. This is the final conjunct.

Do not remove huniq. For example let W 0 = W 1 = 1 and
all other words be zero. Take R = [(0,[(0,1),(0,1)])].
The selected values are true digits and both totals are
two. But E 1 = 0. Repeating a column has hidden the missing
one. Repeating a low in separate rows creates the same
problem without hdesc.

## Integration

For each pair (M,e) in the original goodE ranges take
R = keyRows rows M e, including the empty default. For
a missing key require rowBudget W = 0. This tests even
the keys whose sparse data are absent. For populated keys
read each selected digit from the same W as BP2. Prove
hfield by map membership of the decoder, preserving the
column bound. Use the low mask argument of W21.107 or
check Desc on the lows. Validate column bounds and
distinctness locally. Do not take a later FrontGaps
shapeOK theorem as an input to its own ancestors. Keep
that downstream check intact.

For each of the original nine (e,part) blocks prove the
budget equalities by kernel decision. Apply balance_columns
at every active M and column. List.all_eq_true and the
original inactive branch give goodE. Thus rows_good and
bins_of_good are unchanged. No external arithmetic equality
is an axiom. W can be arbitrarily large and the addition
must be ordinary Nat addition without truncation.

## Arithmetic and sensitivity

Run python3 -I -B docs/reduction/scripts/ReaderBinBalance2752.py.
The script uses the historical column words reconstructed
from the rows, independent of the future rowN comparison.
It verifies the aggregate identities and the original
per-column ones on 1584 keys. Removing any single positive
entry decreases the aggregate strictly in all 156588 cases.
There are 33951 lows, 712971 column projections and
2781148 potential first-hit list comparisons for one
full colRow sweep with no cache sharing.

Price just one traversal of those comparisons at 20 μs
each for a gross 55.62296 s. Charge 100 μs per sparse
entry for sum and shape work and reserve 14.96416 s for
the extra proofs and large totals. Net −25 combined CPU s,
+18000 B and zero μG. At a 30% replay fraction use
−17.5 s elaboration and −7.5 s replay. Do not claim a
second discount on rowN evaluations, table decoding or
shapeOK. If projection sharing already removes the traversal,
this costs the overhead. Pilot against the same BP2 reader
with and without balance_columns.
