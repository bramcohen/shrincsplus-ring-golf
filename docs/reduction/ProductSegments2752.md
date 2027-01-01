# Consecutive rank checks as a fold

The stored corner checkpoints already supply a function of the run index.
Use a proposition with two explicit endpoints so concatenation never asks
the kernel to reduce a corner list to discover its length.

```lean
def Run {α β : Type} (f : α → β → α) (T : Nat → α)
    (i j : Nat) (xs : List (List β)) : Prop :=
  xs.flatten.foldl f (T i) = T j

theorem Run.empty {α β : Type} {f : α → β → α} {T : Nat → α} (i : Nat) :
    Run f T i i []

theorem Run.cons {α β : Type} {f : α → β → α} {T : Nat → α}
    {i j : Nat} {x : List β} {xs : List (List β)}
    (h : x.foldl f (T i) = T (i+1)) (tail : Run f T (i+1) j xs) :
    Run f T i j (x :: xs)

theorem Run.join {α β : Type} {f : α → β → α} {T : Nat → α}
    {i j k : Nat} {xs ys : List (List β)}
    (a : Run f T i j xs) (b : Run f T j k ys) :
    Run f T i k (xs ++ ys)
```

The empty case is reflexivity. Flattening a cons or append yields an
append, so foldl_append followed by the first equality reduces the goal
to the second. Take f to be the packed step and T zero the initial
state. T (i+1) is encS of the stored entry at i. Keep exactly the old
boundaries and one kernel decision per run. For positive m first rewrite
each head with foldl_stepK_eq_groups and the verified group equality.
At m zero a run may itself concatenate pieces, so use foldl_append to
recover the small old checks. Join the resulting interval proofs, rewrite
the full corner enumeration by the existing cornersAtK lemmas and use
associativity. No claim is made about the stored entries without checking
the transitions. The pilot is shape 4, m one, runs 0 through 5 inclusive.

## Local run indices at a shard boundary

For positive m, every output checkpoint within one fold module comes
from the same store at consecutive indices. The first input may come
from another store. Keep that input as an explicit parameter. For
nonempty lists of pieces the following elimination rule exposes precisely
the two endpoints needed by the slice.

```lean
theorem Run.out {α β : Type} {f : α → β → α}
    {xs : List (List β)} {s : α} (read : Nat → α) (d : Nat)
    (h : Run f (fun i => if i = 0 then s else read (i-1)) 0 (d+1) xs) :
    xs.flatten.foldl f s = read d
```

Both endpoints reduce by definition, so use h. Given n pieces set
d = n−1, read i = encS of the checkpoint at offset + i. This does
not require evaluating any equality of stored states. Apply Run.cons n
times and close by Run.empty. For the slice, unfold the flattened list
of pieces in each resulting equality by flatten_cons and flatten_nil,
then foldl_append. The final fold expression is exactly the left side of
the original sequence of n rewrites, with its last right side as output.
Apply the module equalities in the original order. Leave m zero unchanged.

## Rewriting the positive slices

Run `python3 -I -B docs/reduction/scripts/ProductSegments2752.py` against
the original RankCertK files at cee444f0a. An optional fresh directory
receives the proposed 60 replacement folds and 16 modified slice files.
Use the Run.out extension of Uniform2752ProductSegments. The generator
checks the input and output endpoints of each transition, store offsets,
corner group names and complete order of the original rewriting chain.
The 18-line report has SHA256
`90a9ed37910eadf3ccc2c7ba2e075c2e08648e2b14da0a5f9bb38d504971989b`.
The proposed source has SHA256
`e826d39774104de197be885598272c92b1085757394a33bd1b8ce539d109e269`
over sorted basename, NUL, file contents, NUL records.

The 368 kernel decisions stay separate. Fold source drops from 175,968
to 63,392 raw B. Slice assembly drops another 1,604 B. The raw reduction
is 114,180 B before the helper. For a cautious projection subtract the
118,504 B *planned* charge for those 60 folds, add 63,392 B, and take
no credit for the assembly change. The resulting 55,112 B improvement
excludes the helper change and remains conditional on validation.
