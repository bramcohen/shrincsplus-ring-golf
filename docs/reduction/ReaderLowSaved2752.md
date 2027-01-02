# Read the original packer triples

W21.174 at 00863fc2f follows the final section of NonceLowMarks2752.
Let lowSlot A p u i be degreeNode at row 45 and the active guard
column and degree for i = 1. Otherwise take row i-2, its sibling
column and its digit. No conclusion at 2 or 3 is requested.

~~~lean
theorem lowSaved {d' w' z' : MachineState} (ret : Retained x d' w' z' s t)
    (rows : OrdinaryRows x a) (held : OwnerInputs a s)
    (i : ℕ) (range : i = 1 ∨ 4 ≤ i ∧ i < 48) :
    ordinaryNode s (addr i) = lowSlot ret.a (widen (packed x.p))
      (U (sampled x.sk x.h) x.h) i
~~~

Take the actual log from rows.logged. Rewrite its depth by depth_eq
and use signerDescent with the empty initial invariant. From the
copy output to s compose kept.inputs with held. Apply OwnerInputs.triple
and RowRead.fromWords to move the three lanes as a unit. At 1,
copyWords on out.field gives cell zero. Otherwise put j = i-2.
Rewrite addr i as Row2.dst .siblings (j-2) exactly as in RowRead.mark.
Apply copyWords to out.sibling and rewrite slot_source and cellSlot
as in RowRead.surface. The Written 1 equations conclude both cases.
