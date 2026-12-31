# Review of the common gate comparison

Conditional pass for CommonGate2752 at dd2cf3f99 on
bramcohen/astra-w23-census, including 9.2.2.1–6 with the six
subcases of 9.2.2.5 and 9.2.3.1–3. Checked against the declarations
on bramcohen/astra-w21-measure at 1b319c298. This is a paper audit.

## Evaluation at the common point

Keep the opens and variables of CommonGate2752. The additional
comparison can be stated without exposing a dependent cell.

```lean
theorem same_other (ω : m.Grid n) (a s b t : Fin (2^128)) :
    gateOther (m.gates n ω a s).fams (m.gates n ω a s).bg =
    gateOther (m.gates n ω b t).fams (m.gates n ω b t).bg
```

Put j = (a,s) and b₀ = m.visit n ω j. In Book.gate the argument
b₀.1.2.1 reduces to j and b₀.2.1 reduces to (ω.2.2 j).2.
The index of the site is ⟨ω.1,j,(ω.2.2 j).1⟩. Thus Site.gate_families
with exactly those arguments gives same_families by reduction on
the right. The dependent completion word has the correct type
before any rewriting. The site background uses only the data,
plan and options at ω.1, so its equality is reflexivity. Combine
these with hΔ on each side to give same_columns. Rewriting by
the last two conjuncts yields same_other as a function equality.

At any history, query and view the none branch of gateAt now
returns the same background word under some. The some branch
calls the very same Family.ans on the very same dependent cell.
This covers ring, middle and recurrence, including all view
arguments. The availability and hiding maps in ReaderMeasureGate2752
first map record with the common opening over that same history.
No reachability condition enters.

For the upper family, Site.replayUpper keeps chain, fixedP, phys
and W from the common data. It applies uavail to the same mapped
history. Consequently all branch tests in Uniform2752CoupledUpper
are equal. On a chain, availability false gives none. When true
the physical test gives some of the common W at the decoded query
if true, and none otherwise. Off chain fixedP alone selects between
some of W and none. The dispatch equation identifies the decoded
query by gateAt_some and Family.dec_enc.

## Placed words

For g the gate at either pair, state h : TableWord g.fams g.T
using g.place.2.1 from ReaderPlace2752. The projection fams
unfolds to the fams4 expression in the type of place. Rewrite
the two h statements separately by same_families with T fixed.
Now introduce q and the one cell in GCell of the common family.
Applying both rewritten statements to the identical dispatch
and prescription gives the two table entries equal to the same
word. Compose the left equality with the symmetric right one.
Transporting the family after introducing two unrelated cells
would require a further identification.

This uses one completed grid. At an unprescribed free cell the two
fillings can put zero and one respectively, so equality cannot be
extended to arbitrary table entries. No equality of histories or
independent physical exteriors is derived.
