# A scalar input to the joint theorem

Create one Ledger per width, load, case and previous limit. Store denominator,
nonnegative guard prices, menu per flag and raw operators per block and flag.
Generate the flags by mapping over labels b and overwriting each flag label
with its index. Set T0 and T4 by terminalVec (guardRate rate f), then run
Dated.fill to populate mixing tables. Let supplyOf do this pointwise.

For each live selected case at previous k q c, require scalar data in
LedgerProof. It contains a trace selector, weights, populated side needs
satisfying RawPaid, and the following tests on each supported trace of
the selector's fixed menu.

* Weights on outgoing rows are nonnegative.
* DarkOK and the product bound in JointFloor hold for this fixed menu.
* At each entering state Dispatch holds for the **varying** source
  with the trace selector and for the scaled program of JointFixed.

Use the varying source for Dispatch because an outgoing row may also have
edges used by other supported traces choosing a different menu.
In particular no common support hypothesis on all the fixed menus is needed.

```lean
theorem jointOfLedgers (L : Ledgers) (tests : LedgerTests L)
    (books : BookTests (Dated.kernel (supplyOf L))) :
    2^20 * Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 2530580843
```

Map a LedgerProof into FixedCase. Its terminal identities are definitional.
Dated.fillRows discharges the mix field. The quoted field follows by
quoteFloor with row nonnegativity at the actual successor. For dates,
traceSupported transports the supported trace to the varying source,
and its ith edge witnesses EdgeLive. DispatchDate applies since the labels
are the original list by projection after map. Use jointOfFixed.
This reduction leaves both numerical tests and the scalar mass estimates
open. It makes no claim about the runtime of evaluating all mass ratios.
