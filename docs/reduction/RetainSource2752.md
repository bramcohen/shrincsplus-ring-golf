# Source comparisons for joint retain at 2,752

## Shared Lean signatures

Use these names in all three families. Replace Q by the decimal
load q, U by the width 16,32,64, I by the corresponding index
0,1,2, T by the numeral q−1 and J by the stage 0,…,5.
Write the declarations in

```text
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752
```

* q = 3,…,28. `theorem directQ : zRow T ≤ zCap T`.
  The zRow and zCap definitions belong to Joint2752 in
  [RetainJointPort](RetainJointPort2752.md). Use
  `(directQ).trans (by decide +kernel)` to convert zCap to
  the literal dyadic required by LoadQ.direct.
* q = 6,…,28. `theorem billQuU : bill cutsQ T I ≤ N`,
  with N the width literal in LoadQ.uU.
* q = 20,…,28. `theorem guardQuUjJ : guard (setup cutsQ T I) J`.
  This pair is the field LoadQ.uUjJ, before stageOfGuard.

For example the concrete signatures at the first late load include

```text
theorem direct20 : zRow 19 ≤ zCap 19
theorem bill20u16 : bill cuts20 19 0 ≤ 7119060499
theorem guard20u16j0 : guard (setup cuts20 19 0) 0
```

Import `RetainSourceDefs2752` for Walk2752.setup, piece, cuts6
through cuts28 and Source2752.ticks, bill and guard. Keep exactly
one copy of these definitions when assembling the proposed ports.
The generator below emits a standalone specification with the
definitions included. The direct family only needs the joint port.

## Statement

At `be04a7630b`, replace the replay identification in
[Ledger §Missing supplier](Ledger2752.md) by **257 closed propositions**.
The conclusion of their conjunction is

    (∑ i : Fin 26, retainedAt i) ≤ 102328/100 + 123/1000.

The [generator](scripts/RetainSource2752.py) prints each proposition
as a field of a proof structure. There are no variable books, tariffs,
weights, menus, compiler properties or floating point premises.
The terms are proposed Lean, with no build claim. This gives the
source statements and a reduction to them. The numerical propositions
themselves still require proofs.

| Count | Inputs for load q, with t = q−1 | Source proposition |
|---:|---|---|
| 26 | 3–28 | zRow t ≤ N(q)/2^71 |
| 69 | 6–28, each i : Fin 3 | bill cutsQ t i ≤ U(q,i) |
| 162 | 20–28, i : Fin 3, j = 0,…,5 | guard (setup cutsQ t i) j |

N(q) is the exact natural literal in [RetainJointPort](RetainJointPort2752.md).
U(q,i) is the literal from [WalkPort](WalkPort2752.md). The upper
endpoint file can help choose these integers. It is absent from
the Lean theorem. The stronger dyadic bounds also imply the
[RetainJoint](RetainJoint2752.md) billionth ceilings by integer
cross multiplication.

## Fixed source functions

* zRow uses Adjusted.accountRate at lanes shelf (2^500),
  finalLane HistU16B8N1.catalogue (2^500) and
  Temperature.joint sharedRaw.expand, with Load.commonPrice
  and the factor 10⁶. The equality to Adjusted.directPrice
  summed over loads is directOfRows in RetainJointPort. Keep
  these original lane functions for the direct side.
* For the terminal side fix [Bulk.Capped.grid](../../src/Uniform2754ChainWarmProofTraceReady.lean)
  and gridUnit throughout. The former uses Cube16B1.data,
  Cube32B1.data, Cube64B1.data and Cube16B7.data. Its correctness
  proof is validated. Use settingsAt t through load 19, then the
  exact 27 pairs in WalkPort. The cuts are definitions shared
  by the price, test, storage and flight steps.
* WalkPort.piece at p is Load.commonPrice i t times the sum
  over d of Load.unitCap i times [finalTicket](../../src/Uniform2754ChainRadiusProofJointShiftLightTotal.lean)
  grid gridUnit i q (cutsQ i t).1 (cutsQ i t).2 d p, all times 10⁶.
  Sum over d before the ceiling. Include p = 7 with its actual
  denominator. The new bill compares all eight terms directly.
* WalkPort.setup is LeanBridge.binding grid (Event.width i) q
  at those same cuts. Its Setup.state and Setup.old are the
  [source recursions](../../src/Uniform2754ChainWarmProofTraceLight.lean).
  This keeps projection and spill separate. The strict bound on
  the gross mass plus old is stronger than the storage predicate.

## Proposed conversion terms

Continue after the two port modules. Here the generator supplies
the enclosing namespace and opens. The two definitions bill and
guard use just finite source expressions.

```lean
def ticks (S : Thresholds) (t : Fin 28) (i : Fin 3) (p : ℕ) : ℕ :=
  ⌈piece S t i p * 10^9⌉₊

def bill (S : Thresholds) (t : Fin 28) (i : Fin 3) : ℕ :=
  ∑ p ∈ range 8, ticks S t i p

def receipt {S : Thresholds} {t : Fin 28} {i : Fin 3} {n : ℕ}
    (h : bill S t i ≤ n) : Receipt S t i n where
  ticks := ticks S t i
  paid := fun p _ => (le_div_iff₀ (by positivity)).mpr (Nat.le_ceil _)
  room := h

abbrev guard (s : _root_.WarmCore.Intake.Light.Setup) (j : ℕ) : Prop :=
  s.test j = true ∧ ∀ k : Fin (s.q+1),
    _root_.WarmCore.Intake.Light.gross (_root_.WarmCore.Intake.Light.eligible (s.state j))
      s.q k.val + s.old j k.val < 2^192

theorem stageOfGuard {s : Setup} {j : ℕ} (h : guard s j) : AtStage s j := by
  refine ⟨h.1, ?_⟩
  unfold HasLight warmSource
  apply columnStored
  intro k hk
  exact grossEnough s.q (s.state j) (s.old j) k (h.2 ⟨k, by omega⟩)
```

Here [grossEnough](../../src/Uniform2754ChainRadiusProofJointShiftLightGross.lean)
uses local names columnMass and legalMass for gross and eligible.
[Column storage](../../src/Uniform2754ChainRadiusProofJointShiftLightStore.lean)
then gives HasLight directly. No equality with an external saved
stream is necessary. If checked streams are cheaper, use
WalkPort.StreamInput.sound to supply AtStage at the same setup.

For a late load, apply assemble to stageOfGuard in order i then j.
The first component gives Check by List.all_eq_true and the second
gives ready. Pass both to walkQ with three receipts. The term uses
Sources.joined_large, flightUpper grid validated and entire. For
6–19 use just the three receipts and joined_eq_sum. Loads 3–5 use
the three existing measured bounds inside terminalOfRows. The
generated retainFromSource term assembles JointRows and WalkRows
and applies retainOfRows, hence Bulk.retain_natural.

## Reproduction and proof boundary

Run from the root.

```sh
python3 -I -B docs/reduction/scripts/RetainSource2752.py
python3 -I -B docs/reduction/scripts/RetainSource2752.py --emit
```

The second command prints one proposed module with all imports
first, followed by both ports, the source propositions and their
composition. The check counts the fields, matches the exact caps
and verifies the index uses. For example the first late pair is
guard (setup cuts20 19 0) 0. Its storage component ranges over
Fin 21. In all there are 4050 scalar storage bounds. The numerical
work is proving the fields of Evidence. Checking the composition
alone does not prove Evidence. Direct reduction of the unreduced
sums may exceed the resource limits. A faster evaluator needs a
proof of equality or a one-sided comparison with these same goals.
