# Four independent quarters for the recovery checks

At e0630a77a in Alias29.Integer.Recover.Load15 through Load21,
keep all public stage conclusions for stages 1 through 8. For
example the replacement for stage 2 uses these types.

```lean
theorem q2LL : Tree.test a2 t2.left.left = true
theorem q2LR : Tree.test a2 t2.left.right = true
theorem q2RL : Tree.test a2 t2.right.left = true
theorem q2RR : Tree.test a2 t2.right.right = true
theorem q2 : Tree.test a2 t2 = true :=
  Tree.join _ _ (Tree.join _ _ q2LL q2LR) (Tree.join _ _ q2RL q2RR)
```

For a tree t and f, applying Tree.join to the test on t replaces
it by the tests on t.left and t.right, in order. For a split node,
the test is their Boolean conjunction. For a leaf the two projections
are the leaf itself, so either premise suffices. By induction on d
the front of goals after d simultaneous rounds is exactly the list
of tests on projections by the length d words in lexicographic
order, with left before right. The step appends left then right
to each old word. This counts paths with multiplicity even when
they project to the same leaf.

Apply four rounds within each quarter, then decide +kernel on
each of its 16 goals. These are the original depth-six checks.
The two joins inside each half and at the root need no computation.
Keep the existing four-file layout for stage 1 of loads 15 and 21,
where the join is already separate. Other stages can keep the four
proofs in one file with separate declarations. The joined consumers
read the same q1 through q8 and the same data. No change to the
terminal stages or the cache recurrence. The 56 stage roots account
for 3584 checks. Kernel memory and time per declaration need
measurement. No speed improvement follows from smaller source.
