# Two independent shell table boundaries

## Pair

In the Pair namespace of PairBatchFast at cee444f0a, introduce the
following executable expression in a separate file or within each
batch using a shared import.

```lean
def proposal (m n : Mask) : ℕ :=
  let l := wr.map fun p => (p.2, fastCode m p.1)
  let r := wr.map fun q => (q.2, fastCode n q.1)
  (l.map fun p => p.1 * (r.map fun q => q.1 * fastTwo p.2 q.2).sum).sum

theorem proposal_eq (m n : Mask) : block m n = proposal m n :=
  fastBlock m n
```

The lets unfold to the right side of fastBlock. For each of the 36
literal mask pairs in PairBatch0 through PairBatch5, define the value
by evaluating proposal to a numeral. For example

```lean
def v00 : ℕ := eval% proposal (false,false,false) (false,false,false)
theorem check00 : block (false,false,false) (false,false,false) = v00 := by
  rw [fastBlock]
  decide +kernel
```

Keep every check and the unchanged PairFinish. The numeral is checked
independently, even if evaluation returns an incorrect proposal. Leave
the original symmetric lookup and the diagonal in place. There is
no assumption that swapping masks is definitionally equal. The
downstream result is the same, with zero μG change. This replaces
the same allocation as W19.15 and W19.17. No additive credit.

## More

Retain MorePairs at its existing name with the original declarations
from totals onward except checked. Preserve totals and indices exactly.
Move ProductRow, count, rows and checked to a separate importer. There
the retained exact statement is

```lean
theorem checked :
    rows.map (fun z => (z.1,z.2.2.length+1)) = indices ∧
    rows.map (fun z => (z.1,z.2.1)) = indices ∧
    rows.map (fun z => count z.2.2) = totals := by decide +kernel
```

The main module's rates depend only on indices and totals. Its fits
test uses the charge so defined on all nine windows. Its bridge uses
the assumed combined inequality and fits. The diagnostic above
establishes internal consistency only, since its input is itself a
literal. It never links a new physical event to those numerators.
Preserve the full Left.combined assumption and the entire theorem
fromIsolatedAndPairs. No change to price. This is the same cut as
W19.10 with an optional importer for auditing. Count only the old
79,568 planned bytes minus the retained file, subject to earlier
pruning and to the final client graph.
