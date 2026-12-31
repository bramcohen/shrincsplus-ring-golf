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
