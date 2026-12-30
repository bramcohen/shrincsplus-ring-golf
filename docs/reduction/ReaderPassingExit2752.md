# Cutting the final verifier list at the simulated root

Refinement of [Passing queries](ReaderPassingQueries2752.md) step 5.
Use the existing query-by-query simulation of the three calls and
halt in Last.Entry.sim. There is no need to repeat the comparison
code proof. In the namespace of ReaderPassingCalls2752 take

```lean
def FinishCalls (h : Hash) (im : Image) (s : MachineState) (xs : List Query) : Prop :=
  ∃ j : Nat, ∀ fuel, queryList h (Riscv.execute im (fuel+j) s) = xs

theorem sim_calls {β : Type} {R : Execution → β → Nat → Nat → Prop}
    {exec : OracleComp HashSpec Execution} {ideal : OracleComp HashSpec β}
    (sim : ExecSim R exec ideal) (h : Hash) :
    queryList h exec = queryList h ideal

theorem PrefixCalls.finish (a : PrefixCalls h im s t xs) (b : FinishCalls h im t ys) :
    FinishCalls h im s (xs ++ ys)
```

For sim_calls induct on sim. The pure case gives two empty lists.
In query_bind the two constructors have the same q. Prepend q to
the equality of the two continuations at h q. This works even for
dependent postconditions, since the induction hypothesis already
has the modified relation. For finish take i+j from the two witnesses
i and j, and use fuel+(i+j)=(fuel+j)+i.

At the top use accepts_iff to obtain the node z, split bound and
computed-key equality. Follow the reached climb's actual reader,
transport field, token and stored key through its memory equalities,
and use Climb.top_entry. Its six steps finish at u with direction
u.x22=dir. Last.Entry.sim there gives FinishCalls with j=79+Last.count
dir by sim_calls and associativity of addition. The list is queryList
of Pk.root at Last.pair with argument dir. No assumption about sampled
answers is used. Prefix by the six steps, then the climb and dispatch.
To make this list a total function, take the node from the successful
climb report and give a failed report empty root suffix.

For each earlier layer invert dispatch by cases on screen and invert
path by cases on the lower report's value. Both none branches
contradict success. Apply dispatch_calls and lower_calls on the same
state. The preserved words and draw in Next give Before at the next
layer. Apply finish twice to its continuation. Take the output lists
by the same two cases, stopping on failure. Nest these continuations
at indices 0,1,2 before the top. Prefix by through_draw. Finally apply
calls_stable at CYCLE_LIMIT with extra j and evaluate the FinishCalls
equation there. This gives passing_list on the submitted image.
