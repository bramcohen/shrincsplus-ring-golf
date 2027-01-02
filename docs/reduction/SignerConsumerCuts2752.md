# Signer provider cuts on the reduced certificate

## Approach

Keep the installed image. Try to share the proof of the first stopped
return between completeness, termination and price. **Keep the existing
price argument.** Only its dependency on the completeness proof of
the first return has to change. A shared replay that proves just the
endpoint and cost still leaves two large consumers. The calculations
below identify those consumers and price keeping them.

## Estimate

These are measured gross inventories, before replacement. Use the
[scalar reader control](ReaderScalarSource2752.md) at fd9c27ff7 with
the five RL-49 modules from 27a27266f. Run
`python3 tools/replay_notes.py signer_consumer_cuts`. The
[replay](scripts/signer_consumer_cuts.py) uses the pinned shaker and
overlay from [reader_scalar_source.py](scripts/reader_scalar_source.py).
It checks the control total of 60,472,004 R4 bytes. Both roots are live.
A cut blocks traversal at the specified modules. Count all modules that
become unreachable including the blocked modules, then sum their emitted
UTF-8 lengths in the original R4 output, zero for a dropped module.
This does not predict declaration-level changes in modules still reachable.

Force nine roots throughout. They are Top2752KeygenTieFull, SignLogCode2752,
SignLogOwnerRows2752 and the six SignLogCap modules MomentTraceData,
MomentLift, ReserveWitness, MeterPrice, LowerSupply and MomentFreshConcrete.
All are in this control. This last fact matters when comparing with
older certificates lacking the RL-49 price path.

Write O for SignLogOwnerComplete2752, W for Uniform2752CertificateOwnerWalk,
P for Uniform2752CertificatePrice. Read the first replay line in table order.

| Providers blocked | Measured modules | Measured R4 bytes |
| --- | ---: | ---: |
| O | 229 | 965,719 |
| W | 65 | 329,612 |
| P | 64 | 290,541 |
| O W | 562 | 2,326,001 |
| O P | 1,011 | 4,724,800 |
| W P | 129 | 620,153 |
| O W P | 1,694 | 7,323,691 |

The sum of the three individual rows is 1,585,872 bytes. Inclusion
and exclusion assign a further 1,030,670 to O W only, 3,468,540 to
O P only, zero to W P only and 1,238,609 to the three together.
No one of these shared terms can be credited independently.

Let D remove only the edge SignLogCapMomentWitness2752 →
SignLogA5FirstReturn2752. The second replay line uses these rows in
order. Restores are independent. Short names in the restore column
omit SignLog and 2752.

| Change | Restore | Measured modules | Measured R4 bytes |
| --- | --- | ---: | ---: |
| D | none | 0 | 0 |
| D O | none | 733 | 3,247,267 |
| D O W | none | 1,355 | 5,407,818 |
| D O W | S11Owner | 362 | 1,316,940 |
| D O W | OwnerPhysical | 227 | 1,087,896 |
| D O W | RetainedWalk | 868 | 3,607,921 |
| D O W | S11Installed | 486 | 2,054,030 |
| D O W | A5FirstReturn | 562 | 2,326,001 |
| D O W | S11Owner and OwnerPhysical | 68 | 333,711 |
| block A5Stopped alone | none | 1 | 3,888 |
| block BootComplete alone | none | 78 | 542,675 |
| block BootComplete alone | BootOccupied | 7 | 27,656 |

Thus D exposes 3,081,817 additional R4 bytes **conditional on O and W**.
The estimated packed gross for D O W at 47,633,289 / 59,442,634 is
4,333,458 bytes. Keeping both S11Owner and OwnerPhysical leaves only
267,413 estimated packed bytes before any new code. Even replacing
BootComplete alone while retaining BootOccupied has an estimated ceiling
of 22,162 packed bytes on this measure. These are alternative scenarios.
The estimate of added μG is zero only if the original bounds below are
preserved. No net saving is booked against RT-14. The control is different,
and the new proofs and their imports have no measured price yet.

## Worked argument

### Detaching price

Witness uses BootProof.topCall in treeF and treeK_eq. It does not need
TopAgreement.returned. Move the definitions of HT3Clear.returnedPC
from A5FirstCut and BootProof.topCall from A5FirstReturn to a small
common module. Their bodies are the test for PC 0x1010 and selfRunUntil
on SignerLog.image with that test, CYCLE_LIMIT and the signer's initial
treeState. Preserve their namespaces and definitions so no transport of
the evaluation or calls is necessary. A5FirstCut and A5FirstReturn also
import the common definitions. Do not import the old first-cut proof
just for its PC test.

Keep the existing top_call_trace_with_boot proof in CapMomentTopTrace.
Expose the dependencies it used through Witness explicitly. In particular
top_of_front is in HT3LeafReturned, already reachable through the keep
root CapMeterPrice via CapPackedPrice. The enter_quiet and leave_quiet
lemmas are in IndexedBootProof under IndexedBootReturned. The declaration
from_choice is in IndexedBootFrame and miss_halt in PhysicalBoot. The
latter is already imported by CapMomentSeedLive. These identifications
explain why the two definitions can be separated at the paper level.
Elaboration of the changed import lists remains unchecked. D models
only this edge deletion and charges no new text to the old files.

### What a common return must supply

For the same secret key, message and oracle, use the first return to
0x1010 from the initial treeState. The following are sufficient fields
for the top part, read directly from the indicated consumers.

* Price requires the returned state of topCall, equality of ordered calls
  with topTree, the Path at topCut with those calls and PackedTopBack.
  On a miss x10 must be zero. On success x10 must be nonzero and there
  must be a seed TracePrefix from the state with PC set to 0x1018.
  These are the fields of top_call_trace_with_boot. ReachedEstimates
  still requires gaps, stages and reached for the same treeF and markF.
* On success the same proof already gets hit, identity, chosen and kept
  from out.toExit.success. Keep the identity of the chosen pair and
  the BootSpan from top_of_front. The latter lemma supplies TopBack,
  including the zero log and preserved words at addresses 16 and 24.
  With the observed prefix, ordered trace and length bound these give
  Returned.of_top_back as in HT3SelectedTop.selectedTop.
* For the length, take the live path and convert it to a returnedPC
  prefix. Compare with the returnedPC projection of dualTrace on
  pricedReturn, finishing both prefixes at fuel equal to the sum of
  their lengths. The two evaluations are equal, so projecting the second
  component gives equal lengths. The existing bound 4,118,992,405
  suffices for 4,416,094,483. This proves compatibility of the two paths.
  **Using pricedReturn in the replacement would retain its dependencies.**
  The replacement must give the bound itself or pay for that supplier.
* Termination at W uses Reserve.termination_of_walk with keyEvidence
  and installed_owner_walk. This requires WalkAtTop for every hash and
  input. The walk uses an initial budget and progress through all owner
  edges, including the offer and the two pair cases. Returning to 0x1010
  alone proves none of that progress.

### Why the two completeness consumers are expensive

S11Owner uses rows_of_returned and installedCompleteOfCappedRows.
S11Complete then uses cap_tail_le with installedStages and
installedActualCover. The latter goes through A5Actual. The installed
issue statement and lost-key estimate are additional inputs. A
replacement needs the capped tail bound and issue proof even if the
first return is shared.

OwnerPhysicalRows.physicalOwners uses a return for every compatible
oracle to get LaunchSupply and ownerReferenceBound. For the realized
oracle it also uses actualReady, initialIssue and the launch equality.
There is a second path from OwnerPhysical through RetainedIssueBoot to
RetainedBankRetry and A5Retry. Blocking A5Stopped leaves that path.

In particular RetainedWalk.walkCopy needs the saved path, inventory,
paired labels, source membership and a memory preservation statement.
It calls walk.1.inventory with installedBatchInsertion and initialInventory.
Simply replacing jointHit with the successful top return would leave
this other use of the batch proof. Nor does the Front predicate alone
supply the initial bank condition. Its ranges in HT3HeapReturn omit the
interval from 0x800000 inclusive to 0x806a50 exclusive in BootZero.
A replacement has to propagate the relevant memory facts or rederive
the launch result by a different argument.

## Decision and gaps

Detach price as part of a joint replacement only. For a first paper
test require a supplier for the capped rows and actual cover, plus a
supplier for the physical owner reference and launch statements, before
counting the larger scenario. Those suppliers, the independent length
bound, and replacement walk progress are gaps. Kernel risk comes from
replaying the same machine segment separately for each projection.
A single parametrized proof with projected results should avoid that
duplication. Its kernel cost is unmeasured. No change to the signing
program, certificate assumptions or Lean source is proposed here.

The last ten entries on the second replay line price the
[paired owner walk](SignerPairedWalk2752.md).
