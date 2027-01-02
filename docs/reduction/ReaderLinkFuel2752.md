# Queries persist when execution fuel increases

For a fixed image, oracle and machine state prove by induction on
n that membership in the execute query list at n implies membership
at n + extra. The base list at zero is empty. Split on fetch,
ECALL mode, argument validity and ordinaryStep as in calls_stable.
Fetch failure, invalid calls, halting and ordinary faults contribute
no queries. A successful hash call contributes the same head at
both fuel levels. Both continuations start at the identical
writeHash state since the oracle is fixed. Keep the head witness
or apply induction to the tail. A successful ordinary instruction
just advances to the same next state in both runs, so induction
applies after removing the execution charge map.

The machine program and submission output projections leave query
membership unchanged. For any actual signing request q and lower
fuel threshold n, choose CYCLE_LIMIT + n and apply this monotonicity
at CYCLE_LIMIT. This gives recurs im h q (tailEntry sk m) without
a success hypothesis, even if the original execution ran out of
fuel. Through a supplied trace prefix, either q is in that trace
or throughTrace propagates recurs to its endpoint. Recurrence here
means that the request is present at arbitrarily large fuel bounds,
not that the machine issues it repeatedly.
