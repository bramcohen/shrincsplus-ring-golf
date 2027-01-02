# Lower comparison at the counted cut

Use the following two interfaces in Retry.A5. The physical input is indexed
by the actual request state, with the preceding reveal already charged.
The report producer must use this same state and supply the pair list
whose bounds were checked.

```lean
structure Entry (x : Paid) (d w : MachineState) (l : Layer) (y : ℕ)
    (u s : MachineState) : Prop where
  prior : priorTo x d w l s
  req : Request retryExtra x.old d x.p x.n x.k l s
  counts : HasCounts s
  pre : ∃ j, Prefix image x.h (stop l) u s j ∧ j + reportSteps l ≤ allowance l
  frame : LowerFrame u s
  target : (l = .ht2 ∧ y = 0) ∨ readTarget s = y

def ProductAt (x : Paid) (l : Layer) (y : ℕ) (s : MachineState) : Prop :=
  finished x.h (stop l) (addr (judgeIndex l) x.p) (start x.v (baseAt x.p l) y l) ∧
  ∃ t i, Prefix image x.h (stop l) s t i ∧
    i + (684 * Attached.Route.depth x.p l + 682) ≤ reportSteps l ∧
    Report retryExtra x.p l s t ∧ HasCounts t ∧
    MatchReport x.h x.v t l y x.p (baseAt x.p l) (chosenAt x.p l) ∧
    (t.getReg .x10 = 1 → PathWire.Span s t ∧ HeadFrame s t ∧
      ∃ pairs, Picked x.p l pairs t ∧ sourceBounds x.p l t pairs)

theorem entryOfIncoming (launch : Launch x d w) (inc : incoming x d w l y u) :
    ∃ s, Entry x d w l y u s

theorem lowerBodyFromReport (a : Entry x d w l y u s) (r : ProductAt x l y s) :
    finished x.h (stop l) (addr (judgeIndex l) x.p) (start x.v (baseAt x.p l) y l) ∧
    Compare x.h x.v u l y (baseAt x.p l) (chosenAt x.p l)
      (nextReady x d w l) (allowance l) ∧ HasCounts (treeRun x.h u l).1
```

The incoming cases cost 0, 567 and 346. At the top use launch at w and
the specified zero target. For each lower call extend the previous history
by one handed step, retaining its final target, counts and frame.

Concatenate the entry and report prefixes. On selection, take the cursor
from Report.selected and the pairs from ProductAt. Apply cut_framed to
those pairs. Retain two extra results through PathWindow.suffix. The
reveal and advance write outside the path interval and outside the count
table by mark_bounds and the advance store address 0x18f8. Thus the
reveal stop agrees with the next call throughout both regions. Transfer
counts forward through carry_handoff and backward through this equality.
Use row_eq and cursor_eq to construct Stage with the report and reveal
as its two intermediate states. MatchReport identifies the read target
at reveal, and the two target equations carry it to the next call.
TreePath.result identifies the counted reveal with the stopped execution.

On failure use the four-step stopped_zero memory equality to transport
counts. Prefix.finish identifies this endpoint. The same prefix length
bound pays for report_miss. In either case compare_of_paths needs only
the inhabited branch, since the other premise contradicts the case split.
This leaves ProductAt as the independent builder and search obligation.
