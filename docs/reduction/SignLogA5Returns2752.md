# Three returns at one physical report

Use the same ordered list qs at the physical and model cuts. On zero
only the base model is needed. On selection compare cells in the direction
from the chosen model to the physical report, so only one descent needs
to be related. The path parameter of the chosen model is x.p, even
though its starting place may be a projection.

```lean
def Aligned (x : Paid) (l : Layer) (y : ℕ) (t : MachineState) (qs : List Query) : Prop :=
  (t.getReg .x10 = 0 ∧ ∃ b j,
    Prefix image x.h (stop l) (start x.v (baseAt x.p l) y l) b j ∧
    TracePrefix x.h (stop l) (start x.v (baseAt x.p l) y l) b j qs ∧
    b.pc = resultPC l ∧ b.getReg .x10 = 0 ∧ j+4 ≤ CYCLE_LIMIT) ∨
  (t.getReg .x10 = 1 ∧ ∃ b c a f,
    Selected x.h x.v l y (baseAt x.p l) (baseAt x.p l) b a qs ∧
    Selected x.h x.v l y (chosenAt x.p l) x.p c f qs ∧ SameCells l x.p c t f ∧
    ∃ pairs, Picked x.p l pairs t ∧ sourceBounds x.p l t pairs)

theorem productOfReturns (entry : Entry x d w l y u s)
    (path : Prefix image x.h (stop l) s t i)
    (room : i + Retry.allowance x.p l ≤ reportSteps l)
    (rep : Report retryExtra x.p l s t) (keep : Preserved s t)
    (allowed : heapAllowed x.p l qs) (both : Aligned x l y t qs) :
    ProductAt x l y s
```

Preserved gives counts from the input. Both header ranges and the full
path lie in its safe interval [0x420b0,0x80000). On zero use zero_return
to show the trace is empty at any remaining fuel and stopped_zero to
obtain the actual prefix to failure. On selection use after_dispatch and
cut for the corresponding two facts. The two witnesses need not be
identified. The first proves emptiness at every fuel from the report,
and the second supplies an endpoint where all further traces are empty.
Therefore the trace prefix of the base extends to that endpoint with
the same qs. Compose lengths using each model's own budget.

Apply Selected.finish twice to equate the two query lists. Selected.cells
uses shared links from the model to identify every alternative physical
pair witness. Then same_target works for any physical TreePath by stopped
determinism. This yields MatchReport without comparing the base target
with the chosen one. In the zero case base_zero excludes a model hit.
