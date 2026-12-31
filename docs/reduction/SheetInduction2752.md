# One replay proof for all low loads

Generalize the nine applications of sheetStep in replay7. In namespace
Alias29.PairLite.Tape.P1 open Alias29.PairLite.Tape.P2Kernel.Tile and
use the following interface.

```lean
structure RunData where
  q : Nat
  D : Nat
  masks : List Nat
  sheets : List Compact.Sheet

namespace RunData
def choice (p : RunData) (b : Nat) := p.masks.getD (10-b) 0
def plan (p : RunData) : Program := fun b => chooseMask (p.choice b)
def table (p : RunData) (n : Nat) := p.sheets.getD n ([],[],0)
def prior (p : RunData) : Nat → Rates
  | 0 => memo (fastFinish p.q)
  | n+1 => fromSheet p.q (10-n) (p.choice (10-n))
      (joinedStep 16 (10-n) p.q p.D (prior p n)) (p.table n)

def rawAt (p : RunData) (n : Nat) :=
  joinedStep 16 (10-n) p.q p.D (p.prior n)
def target (p : RunData) (n : Nat) := Compact.output (10-n) (p.table n)
def Valid (p : RunData) (n : Nat) :=
  wideOK p.q (p.rawAt n) (p.target n) = true ∧
    rowsOK (p.choice (10-n)) (p.rawAt n) (p.target n) 0 81 = true

theorem covered (p : RunData) (h : ∀ i, i < 9 → p.Valid i)
    (n : Nat) (hn : n ≤ 9) : Below (play p.plan p.q p.D n) (p.prior n)

def rangeOK (p : RunData) (n : Nat) (xs : List Nat) (i : Nat) :=
  rowsOK (p.choice (10-n)) (p.rawAt n) (p.target n)
    ((0::xs).getD i 81) (xs.getD i 81)

theorem byRanges (p : RunData) (n : Nat) (xs : List Nat)
    (w : wideOK p.q (p.rawAt n) (p.target n) = true)
    (v : ∀ i, i ≤ xs.length → p.rangeOK n xs i = true) : p.Valid n
```

Induct on n in covered. At zero rewrite memoEq, fastFinishEq and
play. At n+1, use h n, the induction hypothesis and the reflexive
plan equality with sheetStep. There is no need to prove correct
lengths of candidate lists. The predicates and conclusion see
identical defaults. Only the nine actual plan indices affect play.

For byRanges prove the local check from zero through xs.getD i 81
for i≤xs.length by induction. The initial left endpoint is zero.
For i+1 the left endpoint in v is definitionally the previous
right endpoint. Apply rowsOK_join with the induction hypothesis.
At i=xs.length the right endpoint defaults to 81. This proof does
not require a sorted endpoint list. An empty list makes one test.
For each n supply the explicit interior endpoints and dispatch the
bounded i by interval_cases. Use separate kernel decisions, each
wrapped by the standard as_aux_lemma tactic. This allows the same
Lean proof text for short and long interval lists.

In the PairedLow namespace use the following closing lemma.

```lean
theorem ofRunData (p : RunData) (h : ∀ i, i < 9 → p.Valid i)
    (u : ∀ k : Fin 3, Tape.P1.opening (Event.width k) p.q p.D (p.prior 9)
      ≤ raised k.val p.q * (Event.width k)^p.q) : ReplayBound p.q
```

Take p.D, p.prior 9, p.plan, covered at nine, and u.

## Exact tail candidates

For each stage use Compact.data and load, then Compact.locals and wide.
Replace Compact.tails at all d≥D by Tile.arrival at parameters
16,b,B,f,k,d. The existing arrivalEq identifies this with narrow,
the exact peak of sharing. This avoids introducing the larger
Mass.upperFast at d≥13. For d<D write zero. The packed digits use
416 bits as in Compact.tails. Start the producer at Compact.terminal q.
After constructing a sheet pass directOrWide on the current choice and
Compact.output to the next producer. On indices read by Compact.data,
this is definitionally the value of the corresponding patched function
after its two guards reduce. Compute the nine sheets in descending b
and store them in that order. No producer property is required by
covered. A failure of any leaf or final price invalidates the instance.

At q=8,D=8 only k=0,d=8 can reach the tail candidate branch.
The 51 checks of replay7 used 51 named local lemmas and 51 print
commands. The generalized proof needs only one endpoint list per
stage plus a bounded elimination proof. Price actual bytes after
transcription and compare memory in the queue before extrapolating.
