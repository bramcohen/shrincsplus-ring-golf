# Project quarter interfaces from a single checked root

Compact the T07 and T12 certificate terms at 710b8f9d8. Retain
every quarter statement, the same decision partition and all
axiom reports for the original results. In Alias29.Integer.Recover
the reusable interface is

```lean
theorem four (f : Nat → Nat) (t : Tree)
    (a : Tree.test f t.left.left = true)
    (b : Tree.test f t.left.right = true)
    (c : Tree.test f t.right.left = true)
    (d : Tree.test f t.right.right = true) :
    Tree.test f t = true :=
  Tree.join f t (Tree.join f t.left a b) (Tree.join f t.right c d)

theorem quarters {f : Nat → Nat} {t : Tree} (h : Tree.test f t = true) :
    (Tree.test f t.left.left = true ∧ Tree.test f t.left.right = true) ∧
    (Tree.test f t.right.left = true ∧ Tree.test f t.right.right = true) :=
  ⟨children f t.left (children f t h).1, children f t.right (children f t h).2⟩
```

The leaf case in children repeats a verified value. The split
case uses Boolean conjunction elimination. Applying four twice
requires exactly the sixteen depth-four certificates, in the
same order as splitting twice within each quarter. Soundness
needs neither a balanced tree nor distinct projected subtrees.

In LoadComplement2752's notation set

```lean
theorem stageTest (q j : Nat) (hj : 3 ≤ j) (U F : Nat → Nat)
    (z : Tree) (hw : Tree.test (fun k => broad 16 q j k U) z = true)
    (t : Tree)
    (h : Tree.test (accelerated q j U F
      (Tree.read (fun k => broad 16 q j k U) z)) t = true) :
    Tree.test (fastAt 16 q j U F) t = true
```

Rewrite accelerate_eq in h. For example in Load15 the stage and
its first quarter are now

```lean
theorem q4 : Tree.test a4 t4 = true :=
  stageTest 15 7 (by decide) (memo v3) (memo c3) z4 w4 t4
    (by apply four <;> apply four <;> decide +kernel)
theorem q4LL : Tree.test a4 t4.left.left = true := (quarters q4).1.1
```

Use .1.2, .2.1 and .2.2 for the other quarters. No other module
uses the newly introduced rapid equalities. The single stageTest
application replaces their four rewrites. For stages one to three
retain the previous cuts and use four only for full groups of
two consecutive joins. This is source factoring, with no further
CPU credit.
