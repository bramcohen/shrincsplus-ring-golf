# Which matrix pays a live transition

Let p = Dated.inputs k q c a and fi belong to the matrix block at b < 11.
Abbreviate ChangeSource (p.stateAt (b+1)).1 (p.stateAt (b+1)).2 by Src p b.
Use the following mode in Joint.History.

```lean
def opMode (j b d : ℕ) := if nextCode j b d = 0 then d else 0

theorem sourceMode (k : Fin 3) (q : ℕ) (c : Case) (a : Dated.Data)
    (b : ℕ) (hb : b < 11) (fi : FlagIn) (hf : fi ∈ (Dated.matrixBlock c a b).flags)
    {d : ℕ} {op : Op} {W : QFlags}
    (src : Src (Dated.inputs k q c a) b fi d op W) :
    (opMode c.2.2 b d,op) ∈ (0,fi.plain)::fi.locals ∧
      (d = 0 → op = fi.plain ∧ W = ((Dated.inputs k q c a).stateAt (b+1)).1)
```

For plain this is immediate. For old use stateCodes to get a day on or
after the next boundary. The code is nonzero and survives, so it pays
plain. For localOp use localKeys to get an earlier day. It is nonzero,
consumed at this block, and pays its own indexed matrix.

Given S, incoming state s and v : State → ℚ, require v nonnegative and
supported on EdgeLive (supported S.family c) b s. Require its sidePair
at each bucket and mark to be below phys b fi.f (opMode c.2.2 b d)
(index b s.2.2.1.val) there. If (addr b s).flag = fi.f and every positive
edge has next change nextCode c.2.2 b d, conclude

```lean
Nonempty (PhysicalStep phys p addr b s.2.2.1.val fi op W v (mark b s))
```

by edgeStep, sourceMode and sourceRead. On ordinary dates instantiate
d by (addr b s).change. Then ordinaryCode proves the change condition
and uniqueCodes proves the uniqueness field. With distinct source labels
and the row upper inequality, PhysicalDate.ordinary follows. The zero-row
alternative is PhysicalDate.inactive. This uses no raw matrix bounds beyond
the explicit sidePair test.
