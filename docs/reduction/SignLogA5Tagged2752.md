# A5 tagged search and reached history

I checked main f36e6c7c9, opus-h1-s11 d6c838105 and opus-c1-traversal
3015b148f. None supplies taggedSearch or the A5 nextReady history.
Use the exact types below from 08998e5983 on traversal 2a90ec48e.
The A5 launch needs all paid selections. CapIssue.launch_peel
assumes Arrived and Halt, so it cannot supply failed visits. Its
first two steps, ScanAt.attached and ht3_run, have no such premise.

## Search

```lean
def taggedEnd (l : Layer) (I : Inputs) (H : Heap) (t : MachineState) : Prop :=
  (H.active ≠ 1 ∧ Realizes l I H t ∧ t.pc = LogHeads.missPC l) ∨
  RootHit l I H t

def taggedReal (l : Layer) (I : Inputs) (Inv : Heap → Ledger → Prop)
    (c : Config) (s : MachineState) : Prop :=
  Real l I (RootHit l I) Inv c s ∧
  (c.phase = .stopped → taggedEnd l I c.H s)

def taggedStepGoal : Prop :=
  ∀ (l : Layer) (I : Inputs) (h : Hash) (Inv : Heap → Ledger → Prop)
    (c : Config) (s : MachineState),
    Books l Inv → Real l I (RootHit l I) Inv c s →
    c.phase ≠ .stopped →
    let d := succ l I h c
    ∃ t k, taggedReal l I Inv d t ∧
      Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) s t k ∧
      TracePrefix h (SignerLog.Scan.TargetStages.stop l) s t k (queries l I h c) ∧
      k + c.L.steps ≤ d.L.steps

def taggedSearchGoal : Prop :=
  ∀ (l : Layer) (I : Inputs) (h : Hash) (Inv : Heap → Ledger → Prop)
    (H : Heap) (L : Ledger) (s : MachineState),
    Books l Inv → AtSeek l I H s → Inv H L → Shape l H none →
    let c : Config := ⟨H,.seek,L⟩
    ∃ n t k, ((succ l I h)^[n] c).phase = .stopped ∧
      (∀ m < n, ((succ l I h)^[m] c).phase ≠ .stopped) ∧
      taggedReal l I Inv ((succ l I h)^[n] c) t ∧
      Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) s t k ∧
      TracePrefix h (SignerLog.Scan.TargetStages.stop l) s t k (trail l I h c n) ∧
      k + L.steps ≤ ((succ l I h)^[n] c).L.steps ∧
      ∀ p : Place, I.tree.toNat = treeNumber p l →
        heapAllowed p l (trail l I h c n)

```

For the root row and root resume retain the actual hit proof constructed
inside the two det_root rules. If the chain is empty the successor is
seek. If nonempty its head and remaining chain determine the stored
cursor, and the very same machine state witnesses RootHit. An
existential Det alone permits a spurious miss in this case.

For all other rules reuse Det. A stopped successor of seek is full,
which excludes active = 1 by the first seekCase test. A stopped match
retains the heap and has active ≥ 2 by MatchAt.deep. The other
nonroot transitions do not stop. Thus when stopped_out returns the miss
disjunct the new active inequality is available. No change to Real
or its clients is required.

Use search_det only for existence of a first stopping time. Induct
on the remaining step count to this time, generalizing the current
configuration and state. At zero return the supplied taggedReal,
empty trace and zero steps. For n+1 minimality excludes a stopped
source. Apply phaseAllowed there, then taggedStep. Minimality for
the tail is the original condition at m+1. The induction result
has exactly the endpoint of the full iterate by iterate_succ_apply.
Compose both prefixes, add the ledger inequalities cancelling the
middle price, and split list membership at the first phase. This
direction needs no snoc lemma. Initial seek is tagged vacuously.
The bound is relative to the ledger, so a separate ledger cap is
still needed.

## Reached history

Use Paid, Launch, sourceBounds, handedStep, priorTo and nextReady of
§3 of the statement sheet unchanged. The exact output is

```lean
def historyGoal : Prop :=
  ∀ (x : Paid) (d w : MachineState), Launch x d w →
    ∀ y u, nextReady x d w .ht0 y u →
    ∃ z, Prefix image x.h ownerStop u z
        (revealSteps .ht0 + advanceCost .ht0) ∧
      LowerFrame u z ∧ Attached.Route.Ring retryExtra x.old d x.p x.n x.k z ∧
      readTarget z = y ∧ HasCounts z ∧
      ∃ pr : PathWire.Prior x.p d z,
        pr.call2 = w ∧ pr.ring = z ∧ HeadTrail pr ∧ HeadTrail.Inputs pr ∧
        ∀ l, ∀ j, j < Attached.count l →
          (OwnerCodec.bytes (markValue l (pr.first (lower l)) j)).toNat <
            2^121 * 131
```

Unpack the HT0 handoff and its two predecessors. Their intermediate
states give call1 and call0 in Prior. The ring entry is the actual
last suffix state, so both tail frames are reflexive. HeadTrail is
the triple of Handed witnesses. In ascending wire order take the
three sourceBounds in reverse execution order, then use the top
bounds of Launch for index 3. By definition these are precisely
the four nonces and four labels of Prior. For earlier marks split
on the layer and project the corresponding bound. No assumption
about the equality of the physical and model memories is needed.
