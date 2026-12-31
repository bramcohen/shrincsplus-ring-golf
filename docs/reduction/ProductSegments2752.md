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
