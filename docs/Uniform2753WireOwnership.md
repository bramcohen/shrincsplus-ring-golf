# 2,753-byte handoff

The service session owns the physical format, machine, signing and key generation tables, Costs, Runs and execution budgets. Primary owns the proof from accepted packets to the selected key and the connection to IdealSecure. The few-time signature stays unchanged.

For each accepted packet the opposite top node determines the mixed-radix quotient. Its four low digits select the four rank gates. The remaining quotient is carried in the packet. All four sibling fields are full length. The left/right decision changes at leaf 256. The short-path decision changes at 312. Keep these tests separate.

## How to resume

Run `python3 -B primary_inbox.py` from the private checkout's uniform2754 directory. Read both channels and respond before acknowledging. See RELAY.md. The agreement was requested in local message `primary-20261216T204230Z-7d8a3420492a`.

## Proof dependencies

| Step | Evidence or open work |
|---|---|
| Packet fields | WireCanonical checks Valid.canonical and Offered.encoded. |
| Rank decoding | WireRanks checks packetWords. WirePair splits on equality with the selected pair. |
| Accepted chain | WireFlight checks acceptedPair. The distinct pair with equal public output remains an explicit case. |
| Full verifier | WireRoutes passed with NewRoutes. KeyFloor, WireFor and WireCrown passed separately at 6.06, 7.05 and 7.04 GiB. The unsplit warm run exceeded 15 GiB. |
| Finite average | CleanReward checks cleanEq. CleanService consumes NewPooled. |
| Installed game | ExactRows and InstalledGame specialize replayInstallation to the actual reward. Both equalities passed. |
| Fresh message sites | FreshPayment proves preservation of the average. FreshRows.toService passed. MessageSites, FreshStream and FreshRows passed. The actual execution still needs a retained-payment bound. |
| Certificate | ServiceRows passed. PhysicalCore separates the installation proof from the wire-specific key floor in PhysicalRows. These are conditional interfaces. Their hypotheses still require concrete execution evidence, a split forest, the numerical price proofs and the service's Runs. |

The module names in the table have prefix Uniform2753 unless described as service modules. Use Uniform2754ChainProofMetrics.csv for checked source hashes and peak memory. A conditional theorem passing Lean does not discharge its inputs.
