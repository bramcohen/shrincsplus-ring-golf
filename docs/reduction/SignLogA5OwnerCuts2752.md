# A5 owner exits on traversal 2a90ec48e

Use the statements countTrans, counts, ownerCut and packed from
SignLogInstalledGridA5Statements2752 §4 at 08998e5983.
For the two transports use the following invariant in the namespace
SignerLog.Scan.TargetStages.Retry.A5.

```lean
def Dry (h : Hash) (s t : MachineState) (n : ℕ) :=
  Prefix image h ownerStop s t n ∧ TracePrefix h ownerStop s t n []

theorem drySteps {h : Hash} {s t : MachineState} {n c : ℕ}
    (p : Prefix image h ownerStop s t n) (run : Steps image s n c t) :
    Dry h s t n
```

Induct on run to show that the canonical list at fuel n is empty.
At a cut it is immediately empty even if more ordinary steps exist.
Otherwise use Canon.ordinary_step and the induction hypothesis.
Prefix at zero residual fuel fixes the final state, so calls_split
recovers the empty trace at every residual fuel. This lets Row.returns
and refusal_return supply exactly the same five steps.

A handler takes zero steps. A zero return executes the load, two
branches and jump of Opening.miss. Each is ordinary with source off
ownerStop, giving Dry by composition. Refusal prepends the five steps
above. All three endpoints have unchanged memory, so countFrame and
the memory part of LowerFrame hold for the very same states. Compose
countFrame pointwise and use allCounts.preserve.

For success carry Dry through the three instructions of dispatch.
Repeat the induction on the ordinary reference path of Typed.path
with Dry. During opening use lift_one, excluding the reject arm by
not_reject. In the pack strip use Pack.shift_one, excluding an early
status test by Pack.no_return and positive instruction cost. No
rejection PC can be silently crossed. Finally the three instructions
of packed_on are ordinary and end before the output ECALL. Hence
the trace stays empty, and packed_fetch gives the endpoint and issued
bit. The bound is 84842+3. The only induction invariant added to
the two reference transports is the empty trace at the exact length.

## Joining the physical and isolated exits

Use pairedCounted verbatim from the statement sheet. The following
is the part of ownerBody after unpacking ownerPair. It drops the
Ring and readTarget conjuncts because the remaining proof only needs
the two actual prefixes and their common outcome.

```lean
theorem ownerBodyFromPair {h : Hash} {u s v : MachineState}
    {p : Place} {r : Salt} {a : BitVec 256} {y : ℕ}
    (pre : Prefix image h ownerStop u s 359) (fr : LowerFrame u s)
    (ok : HasCounts s)
    (pair : pairedCounted h p s (ownerStart v r a p y) 700000000) :
    finished h ownerStop (.leaf p) (ownerStart v r a p y) ∧
    ((evalWithAnswerFn h (owner v r a p y)).2 = some () →
      Succeeds image h u (700000359+1)) ∧
    ((evalWithAnswerFn h (owner v r a p y)).2 = none →
      Miss u (haltRun h u).1 .owner (haltRun h u).2.steps 700000359 ∧
      HasCounts (haltRun h u).1)
```

Split the paired outcome once. On success append the two packed
paths to the same witnesses. On failure append the two ownerCut
paths, retaining the count frame on the physical one. The isolated
suffix is dry in each case, giving finished by goodTrans. On
success the isolated issued bit rules out none. Prefix the physical
run with the 359 steps and use halt_link for the final instruction.
On failure log_not_issued rules out some. Apply owner_result to the
physical run once and rewrite both state and length. Compose the two
count frames starting at s. Counts before the reveal at u are never
required. The proof still needs ownerPair from the search induction.
