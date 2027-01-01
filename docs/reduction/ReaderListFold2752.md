# A shared fold for the fast and marked row proofs

W21.46 estimates 30000 B saved, 0 μG and 0 CPU s credited.
Risk is medium. Keep the executable rows exactly as written.
In Alias29FastRowsProof after abstractRow, use the same namespace
and opens for this statement.

```lean
theorem foldFast_eq (b v x y z w : ℕ) (l : List Atom) :
    l.foldr (fun e r => abstractRow FastRows.cnt b v x y z w e + r) 0 =
      fastList b v x y z w l := by
  rw [cntFast, ← specializedList_eq, specializedList]
  have t : specialized b v x y z w = abstractRow cnt b v x y z w := rfl
  rw [t]
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, ih]

#print axioms foldFast_eq
```

For an arbitrary list replace the count function by cnt once,
using cntFast. Rewrite fastList as the sum of specialized rows
by specializedList_eq. Its specialization is definitionally the
displayed abstractRow at cnt. At nil both expressions give zero.
At cons the fold and map-sum both prepend that atom's value by
addition on the left, so congruence under addition finishes the
inductive step. This uses no permutation or associative rewrite.

## Instantiation

Retain the exact public statement and give the closed list
explicitly. For example in Alias29MarkRowsProof use

```lean
theorem markC_1_ok (b v x y z w : ℕ) :
    FastRows.markC_1 b v x y z w =
      fastList b v x y z w (masked 1 (aligned 0)) :=
  foldFast_eq b v x y z w (masked 1 (aligned 0))
```

Here the mask gives the singleton atom ⟨0,0,0,8,0⟩. The fold
puts zero on the right. Its left summand uses the test
cap b + 1 ≤ x, the four identical capped arguments and the
factor 8 times v to power zero. These are precisely the body of
markC_1, since FastRows.cap and cap agree by reflexivity.

For each model theorem the existing proof reduces the list to
literal atoms by reflexivity, then simplifies only map on nil
and cons and sum on nil and cons, and finishes by reflexivity.
For a literal list those same four simplifications produce
exactly the nested additions of the right fold, by induction
on its length. The final reflexivity holds for arbitrary g.
Substitute FastRows.cnt for g. The existing local equality u
identifies the executable function with the corresponding form
at FastRows.cnt by reflexivity. Thus conversion suffices on the
left for each specialized application. Crucially the new proof
uses FastRows.cnt inside the fold. Putting cnt there directly
would require a separate propositional rewrite at each site.

## Accounting

Run `python3 -I -B docs/reduction/scripts/ReaderListFold2752.py`.
At 339386afd the 13 Fast and 28 Mark blocks save 13253 and
26843 B respectively. Remove each form, its model theorem and
the corresponding proof body, retaining the original statement.
The two files are the only source hits for these helper names.
Leave all direct reflexivity cases and dispatchers alone.
Reserve 2048 B for the shared proof and reporting, and 8048 B
for overlap with global shortening or fallback proofs. Reprice
if other cuts claim the same bodies. Check elaboration cost in
the queue, particularly conversion of the longer masked lists.
There is no execution or timing claim for this paper proposal.
