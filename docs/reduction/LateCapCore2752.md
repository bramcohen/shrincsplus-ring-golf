# Isolating the late cap

The private import closure on 4d2fddaab is 384216686 bytes for
Uniform2752LateFormulaPort and 361718381 bytes for the single
Uniform2752LocalFourHM1Caps import. It supplies the name lateSum and
a rational comparison, both independent of the rate construction.
The direct proof uses neither. Move that import to the two wrappers
that mention lateSum. State the core conclusion in expanded form
in the existing Physical namespace.

```lean
theorem lateFormulaCore (rows : FormulaRows) : Edge.late * 10^6 ≤ 1144
```

Apply weightedLateAt as in LateFormulaPort2752 and compare
1199570944/2^20 to 1144 by equality after multiplication. This
depends only on rational arithmetic. By the definition in
Uniform2752LocalFourM1, the conclusion is definitionally the late
field. The original named wrapper can apply lateFormulaCore directly.
This separation is for isolated validation and attribution. A combined
target already importing LocalFourM1 does not save its whole closure.
