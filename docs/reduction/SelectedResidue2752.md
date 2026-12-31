# Exact comparison of successful layer results

Work at `bramcohen/astra-w21-measure` `ba6f06536` in the namespace
and opens of ReaderInstalledSelectedResult2752. This is a reduction
for the **result pair** only. The four Selected hypotheses are on
the two actual executions. Each execution has its own query list
shared between its own base and chosen run.

## Statements

```lean
variable {x y : Paid} {l : Layer} {b c t v : MachineState}
    {a d e f : Lower.Pairs} {qs rs : List Query}

theorem selectedResidue
    (bx : Selected x.h x.v l (input x l) (baseAt x.p l) (baseAt x.p l) b a qs)
    (cx : Selected x.h x.v l (input x l) (chosenAt x.p l) x.p t d qs)
    (by' : Selected y.h y.v l (input y l) (baseAt y.p l) (baseAt y.p l) c e rs)
    (cy : Selected y.h y.v l (input y l) (chosenAt y.p l) y.p v f rs) :
    (result x l).2 = (result y l).2 ↔
      Lower.label (lower l) (row x.p l) d t % Lower.divisor (lower l) =
      Lower.label (lower l) (row y.p l) f v % Lower.divisor (lower l)

theorem selectedWords
    (bx : Selected x.h x.v l (input x l) (baseAt x.p l) (baseAt x.p l) b a qs)
    (cx : Selected x.h x.v l (input x l) (chosenAt x.p l) x.p t d qs)
    (by' : Selected y.h y.v l (input y l) (baseAt y.p l) (baseAt y.p l) c e rs)
    (cy : Selected y.h y.v l (input y l) (chosenAt y.p l) y.p v f rs)
    (lo : t.getMem (Lower.sibling (lower l) (row x.p l) 0 d) =
          v.getMem (Lower.sibling (lower l) (row y.p l) 0 f))
    (hi : t.getMem (Lower.sibling (lower l) (row x.p l) 0 d + 8) =
          v.getMem (Lower.sibling (lower l) (row y.p l) 0 f + 8)) :
    (result x l).2 = (result y l).2
```

## Proof

Rewrite the left side of the equivalence by selectedResult bx cx
and selectedResult by' cy. Both first components are true. Apply
path_target from [SignLogSegments2752](../../src/SignLogSegments2752.lean)
to cx.finish.2.2 and cy.finish.2.2 separately. These are precisely the
two Lower.Output witnesses with their respective cursor, row, pairs
and final state. After rewriting, the forward implication is congruence
of Prod.snd, and the reverse is congruence of Prod.mk true.

For selectedWords apply the reverse implication. Unfold Lower.label
in [SignLowerPath](../../src/SignLowerPath.lean) and reduce its let.
Rewrite the two memory reads with lo and hi. The values and the
remainders are then identical. No identification of d with f, of
the two sibling pointers or of the paid places is needed.

## Limits and use

In the common-place application of ReaderUpperAcross2752 §§1–5,
the two launches have equal keys, equal top targets, equal layer
inputs and answer agreement off tag 3. Given the two entries and
the successful left result, §3 constructs the two base runs and
two chosen runs with a single search tag. The none branch contradicts
left success. The some branch compares each base to itself and the
two chosen runs to one another at the shared place. §4 replays the
right selections on the right hash by separately checking its build
prefix and the common search suffix. In this application f = d,
and rewriting the right place to the left gives lo and hi from
SameCells. The link field can be discarded at this consumer.
This gives the same conclusion as selectedAcross.

When the query lists differ across runs, the theorem continues to
apply. But the two lists **within** an execution must agree as
required by selectedResult. It does not transport a successful flag
to a run with no chosen witness. In particular the different-key
finish comparison in §4.5.2.2.3 of the census cannot be promoted
to Selected just from Won. Equal residues also do not give word
equality. For a positive modulus n, 0 and n have equal residues.
A caller needing nonce, sibling or bank bytes must retain the
corresponding record equations. No change to a security allowance
or a measured cost is claimed.
