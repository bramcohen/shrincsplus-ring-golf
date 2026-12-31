# Carry two checked functions between Alias stages

Use this after [ProjectionTrees2752](ProjectionTrees2752.md) on the
B through F files for loads 7 through 28. In Alias29.Integer use

~~~lean
structure CheckedStage (q d : Nat) where
  v : Nat → Nat
  c : Nat → Nat
  V : v = uniform 16 q d
  C : c = phase 16 q d

namespace CheckedStage
variable {q d : Nat} (s : CheckedStage q d)
def a := uncached 16 q d s.v s.c
def b := fun k => broad 16 q (10-d) k (memo s.v)

def advance (data : List Tree)
    (w : Tree.test s.b (fetch data (2*d+1)) = true)
    (h : Tree.test s.a (fetch data (2*d+2)) = true) :
    CheckedStage q (d+1)
~~~

Start with v0, a0, V0, A0 from A. For advance take v and c to
be the tree reads on the two indicated tests, in that order.
By rewriting s.V the definition of uniform at a successor gives
the uncached b equality. For a, firstWidth 16 (11-d) equals 16
by cases on its test. Thus s.V and s.C give both inputs of
phaseNext at width 16. Applying cached with each respective test
proves the two successor equalities.

At a concrete successor r in 1 through 9 the two indices reduce
to 2r−1 and 2r. The base and these steps therefore give exactly
the original functions by unfolding the record projections, including
the entries of memo. The closed kernel calls can still use the
cached functions. Do not rewrite their arguments to the recursive
reference model during the checks. Keep the phase test name and
its two inputs, including the statement in load 28

~~~lean
theorem q4 : Tree.test a4 t4 = true
~~~

Use the original phase split and the original uniform decision.
Expose the two equalities as record projections to the size proofs.
Restore the names v9, c9, V9 and C9 at the exit for the G consumers.
The remaining widths and their terminal checks are unchanged.
Count only the net change after the earlier projection blocks.
Recheck kernel resources for the projections and all size users.
