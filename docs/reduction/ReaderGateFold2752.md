# Use the placement gate for both Reader population routes

Work at b1b3122f5 in the Seed namespace of ReaderPlace2752.
The off-table gate implies the placement identity at its actual
table T. No converse is needed.

```lean
def ReaderGateOff.toPlace {sz : Sizes} {K V : Type}
    (G : ReaderGateOff sz K V) : ReaderGateP sz K V
```

Copy the matching projections, including T, sk, ho, hb, rs and us.
Prove the remaining Place field as follows.

1. Obtain gd from gate_disj4 exactly as in coupledFour2752_off.
   Apply prescribed_off with G.hN to prescribed_canon G.Δ G.T₀ G.hD.
2. Apply tableword_off with G.hN to tableword4_cells using G.hQ,
   G.cw, G.hR and G.hU, as in coupledFour2752_off.
3. If deepAt and gateAt are both none and Gen is false, neither
   FreeDeep nor FreeGate can hold. Each would supply a some lookup.
   Thus not_mem_N0 applies, so G.hN gives G.T q = G.T₀ q. Use G.hT
   and the contrapositive of G.hI to conclude G.T q = G.bg q.
   Requiring only the weaker Background field would insert a further
   premise here and would not suffice.

Build the structure directly, with the proof confined to its place
field. Then its data projections, especially fams and T, reduce
definitionally. Use coupledFour2752_place G.toPlace in the old
coupledFour2752_off signature. Import ReaderPlace2752 there. The
two local lemmas bgform_off and background_off are no longer needed
on the route. Keep them optional if required by other callers.

In ReaderPopulation2752 retain gridBounds_of_place_pop and define
gridBounds_of_gates_pop by partial application, with the exact
binders from its original signature through G (lines 181–192).
Use an inferred result type to avoid printing the remaining binders.

```lean
  := gridBounds_of_place_pop F Tg Q z hu Us X fee η count source pg x1
       Δω dω tω xω (fun ω a s => (G ω a s).toPlace)
```

Use def with inferred type and print axioms. All later fields of
the original signature reduce to those of the placement route.
In particular gridService, gridDest and gridIE agree with the P
versions on the converted gate by definition. The count, source,
sign split, coupled service and three population bounds are identical.
An audit outside the submitted imports can keep the old full
statement and apply the new declaration with the original arguments.

The duplicate declaration spans 6,617 B through the blank line
after it. Its prefix through G occupies 912 B before replacing the
keyword. Subtract the partial application and net cost of the gate
conversion. This is incremental to ReaderOnePath2752 and uses no
saving from discarding independent roots. All constants are unchanged,
so the additional charge is zero μG.
