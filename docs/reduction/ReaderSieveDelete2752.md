# Construct each deletion family by a single suffix traversal

Target H G5.1 at 9b5586cc3, the largest historical family after
the obsolete Chain rows are discounted. The eight BandSievePieces
modules spend 1548.81 user seconds. The replacement below preserves
their exact cover predicate and uses no probabilistic relaxation.

## Recurrence and proof

In Uniform2752InteriorBandSieveProfileA with its opens, take

~~~lean
def splitA (A : List Arc) : List Nat → List (List Nat × List Nat)
  | [] => [([],[])]
  | j :: p =>
    let tail := splitA A p
    let keep := tail.map fun r => (j :: r.1,r.2)
    if 0 < loA A j ∧ hiA A j < width ∧ 3 ≤ ageA A j then
      keep ++ tail.map (fun r => (r.1,insertSorted (ageA A j) r.2))
    else keep

def dropsA (A : List Arc) (p : List Nat) :=
  if p.Nodup then (splitA A p).map fun r => (r.1,r.2,mult r.2)
  else deleteA A p

theorem dropsA_eq (A : List Arc) (p : List Nat) :
    dropsA A p = deleteA A p
~~~

For every duplicate-free p prove that splitA equals the map over
subs (canDelA A p) of

    chosen ↦ (p.filter (fun j => !chosen.contains j),
              sortNat (chosen.map (ageA A))).

First show by recursion on a list that every member of every subs
choice belongs to the list, by the two append alternatives. Thus
j outside p belongs to no choice from canDelA A p. For the empty
list there is precisely the empty choice. At j :: p apply the
induction hypothesis to p. For an unchosen j, filtering retains
the head and produces the old tail. When j passes the deletion
test, subs appends exactly the choices j :: chosen in the old
order. The new filter drops j, and membership in j :: chosen
on every tail element reduces to membership in chosen since the
original list has no repeats. Use List.filter_congr for this
step. The age list for this second part acquires a single head.
Unfold sortNat as foldr to get insertSorted. This proves the
ordered equality including all multiplicities.

By induction on the second argument insertSorted a l is a
permutation of a :: l. In the recursive case use the induction
permutation under cons and then swap. Hence sortNat l is a
permutation of l by foldr induction. The value mult is invariant
under permutation because length and all six counts agree and
the mapped factors have equal product. Map this equality over
the split identity to get dropsA_eq. The fallback is essential.
With p = [j,j] and j deletable, selecting the first occurrence
in the old code filters out both copies, while the recurrence
keeps the other one.

Make a second definition of sliceE using dropsA in place of
deleteA. Function extensionality and dropsA_eq give equality
before any computation. Use that equality in a single generic
transfer for the Boolean all check. Keep the same split points,
column lookup, fee and okE tests. The old all_split and PieceOK
assembly can consume the transferred results verbatim. Avoid
unfolding the old deletion function in each kernel decision.

## Two exact specializations

* Pack the 69 values of arcsL into one Nat in base 2^32, using
  low, high, age and index in four consecutive bytes per entry.
  At a valid j extract with a right shift by 32j followed by
  four byte projections. Return the default zero tuple at j ≥ 69.
  Prove the finite list of 69 comparisons with getD once and
  eliminate the bound test outside by length. This supplies
  loA, hiA and ageA without repeated list walks. For a generic A
  retain the old functions. Use the specializations only at arcsL.
* Only 32 different sorted age lists occur. Use a small prefix
  tree with a default mult argument on unrecognized lists.
  At each recognized leaf check the exact list including its end,
  and prove equality to mult by reduction once. Equivalently use
  the 35 sorted lists of length at most four on ages 3,4,5.
  Keep the fallback for longer and unrecognized inputs.

## Count and sensitivity

On the SetsData literals at 9b5586cc3 I counted 42806 pairs, all
with distinct increasing arc indices within a set. Removing the
three pairs with length three and gap zero leaves 42803. For a
set of length n with d deletable indices the old number of
filter visits is n·2^d. For a chosen subset of size k the number
of equality tests in contains is k(k+1)/2 + (n−k)k, since the
positions of its own members sum to the triangular number.
The six counts inspect 6k elements. These are expansion counts
before any reduction sharing.

| Activity | Count |
|---|---:|
| Final entries | 352211 |
| Old filter visits | 1746233 |
| Old membership comparisons | 2499254 |
| Old multiplicity count visits | 3432738 |
| New head tests across sets | 210196 |
| New keep branches | 630106 |
| New delete branches | 309408 |

For the last two rows start r=1 at the end of each set. Add r
to keep at each position. At a deletable position also add r
to delete and double r. In particular the sum of new deletes is
352211−42803. These counts do not measure kernel time.

| Direction | Δ μG | Δ CPU s | Δ source B | Risk |
|---|---:|---:|---:|---|
| spend | 0 | −176 | +12000 | high |

The joint pilot assumes one quarter of the eight modules' user
time goes to deletion and half of that is avoided, with 18 s
extra proof checking. Allow 6000 bytes for the recurrence and
transfer and 6000 for both specializations. No import credit.
Measure Pieces6 with its original splits first. Reduction sharing
of repeated small inputs may make the table unnecessary. Keep
this conditional on the same cover appearing in the G5 design.
Do not deduct it from a dense matrix model or a replacement
that already omits these proofs.
