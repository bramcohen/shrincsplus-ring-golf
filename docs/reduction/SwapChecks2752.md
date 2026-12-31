# Stage records and transitive size proofs

The 110 Check B through F files at 1200eba18 plus CheckedStage
are insufficient as a standalone swap. For example Check07G
only needs stage nine but Check07I imports G and rewrites with
C1 and V1, which disappear. Include the supplier's I proof
changes for all 22 indices 7 through 28. A comparison with
d567274d44 gives exactly 176 rewrite changes and no statement
changes in these files. Print axioms for each affected module's
component results alongside sizeAll.

Use this invariant in Alias29.Integer.

```lean
structure CheckedStage (q d : Nat) where
  v : Nat → Nat
  c : Nat → Nat
  V : v = uniform 16 q d
  C : c = phase 16 q d
```

For s : CheckedStage q d let s.a be uncached 16 q d s.v s.c
and s.b be fun k => broad 16 q (10-d) k (memo s.v).
The required step in namespace CheckedStage is

```lean
def advance (s : CheckedStage q d) (data : List Tree)
    (w : Tree.test s.b (fetch data (2*d+1)) = true)
    (h : Tree.test s.a (fetch data (2*d+2)) = true) :
    CheckedStage q (d+1)
```

Start from v0, a0, V0 and A0. At each step rewrite the broad
function with s.V. The uniform recurrence is definitional.
For the phase recurrence firstWidth 16 (11-d) is 16 on both
branches, so phaseNext applies using s.V and s.C. Apply cached
to each equation and its test. This proves the invariant for
the two Tree.read functions. Iterate nine times. Re-export
v9, c9, V9 and C9 for G. The 22 unchanged G modules use no
retired names. For the earlier stages use projections directly.
For example

```lean
theorem size1u16 : shapeSafe 7 10 (phase 16 7 1) ∧ singleSafe 7 (uniform 16 7 1) := by
  rw [←s1.C,←s1.V]
  decide +kernel
```

This keeps all 286 I statements. Rebuild I for every index to
exercise the transitive dependency as well as all G imports.

## Isolated 10 comparison

Use d567274d446ca8cf5e1454e2cc4c305627e170eb as the parent for
this comparison. The earlier stack above supplies the argument
only. Carry this supplier group and its lakefile entries alone.
Install the S10 stage and size changes of 7c11bf2cf alone.
The T10 compact proof scripts are a separate experiment.
Probe all 41 roots. The 22 G through I chains must retain all
caller statements and carry the stage record through the size
checks without naming a retired stage field.
