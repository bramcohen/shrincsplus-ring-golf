# Subchecks preserving every interleave piece

Use this in preference to renumbering pieces in
[InterleaveMask](InterleaveMask2752.md). The downstream SievePieces
files mention the original queues by name. Keep pc0 through pc43,
L0 through L43, il0 through il43, SetsIndex and the column consumers.

In the Complete namespace beside interleave_sound use

```lean
variable {π : Type} [BEq π] [LawfulBEq π]

theorem joinInterleave (cf : List Nat → Nat) (pf : List Nat → π)
    (ps qs : List (List Nat)) (A B C : List (List (List Nat × π)))
    (ha : interleave cf pf ps A = true)
    (hb : interleave cf pf qs B = true)
    (la : A.length = 21) (lb : B.length = 21) (lc : C.length = 21)
    (rows : ∀ i : Fin 21, C.getD i.val [] = A.getD i.val [] ++ B.getD i.val []) :
    interleave cf pf (ps ++ qs) C = true
```

Induct on ps generalizing A and C. When empty, ha says every row of
A is empty by List.all_eq_true and List.isEmpty_iff. For each i < 21,
A[i] is a member by List.getElem_mem. Thus rows implies C[i] = B[i].
Use List.ext_getElem with lc.trans lb.symm, specializing rows at
⟨i, by omega⟩ and rewriting getD via List.getD_eq_getElem?_getD
and List.getElem?_eq_getElem. Substitute C and use hb.

For p :: ps unfold interleave in ha and split just as in
interleave_sound. The empty lookup contradicts ha. Write c = cf p,
A.getD c [] = x :: rest. The two Boolean comparisons of x succeed
and the tail succeeds on A.set c rest. By lt_of_getD_ne, c < 21.
Specialize rows at c. The new head in C is the same x and its tail
is rest ++ B.getD c []. Apply the induction hypothesis with
A.set c rest and C.set c (rest ++ B.getD c []). Lengths are unchanged
by List.length_set. For the updated rows at i split c = i.val.
In the equal case getD_set_eq on both sides gives reflexivity.
Otherwise getD_set_ne twice reduces exactly to rows i. Recombine
the two successful comparisons and the tail by Bool.and_eq_true.
This argument requires no re-evaluation of profiles.

For a pilot split an existing piece into a prefix and suffix, e.g.
500 and 1000. Use the same proposal on each interval and check
interleave separately in small modules. The suffix can itself be
split recursively. The public piece can keep its original L literal.
Prove the split equality on pc and all three lengths by decide +kernel.
Prove rows by decide +kernel over Fin 21 using only literal lists.
Rewrite the public pc by its split equality and apply joinInterleave.
Filtering and mapping commute with append, so each of these closed
row comparisons has the expected order, including duplicate paths.
Alternatively construct the public L as the map over List.range 21
of the two literal rows appended. Prefer the original literal if it
is cheap to generate, to keep downstream getD checks shallow.
