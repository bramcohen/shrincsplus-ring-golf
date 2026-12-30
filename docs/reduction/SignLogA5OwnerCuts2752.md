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
