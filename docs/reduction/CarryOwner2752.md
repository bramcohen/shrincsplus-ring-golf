# Owner exit with a carry-indexed row permutation

Work on 37e1044fc in Uniform2752.GiveUp.LogRows.Orders.OwnerModel.
Use the opens of ReaderOwnerFirstExit2752, the mask and LogRows
names from Uniform2752ReaderCarryLog and row2752 from MaskClasses.

```lean
variable {D : Finset Query}
    (hb : Alias29.U2754.Images.Bank.book ⊆ D) (C : Calls D)
    (σ : ∀ p, Fin (newCT 0) → Equiv.Perm (J D p))
    (input : ShrincsGolf.Input legacy2752.sizes .sign)

def carryBasis : OwnerR1 D where
  carry := ownerCarry hb C
  high := ownerCarry_hi hb C
  rho p x := σ p (ownerCarry hb C p x)
  exterior := by
    intro p x y same
    apply congrArg (σ p)
    apply ownerCarry_hi
    intro d hd
    apply same d (upperHiLeaf_le _ p hd)
    intro j eq
    exact Classes.hoff_leaf Alias29.U2752.MaskClasses.classes2752 D deepAt
      deep_classes_none p j (eq.symm ▸ hd)

def rowHash (p : Place) (c : Fin (newCT 0)) (v : J D p → Ans) : Hash := fun q =>
  if mem : q ∈ D then
    if row : row2752 q = some (.leaf p) then v (σ p c (Basis.coord mem row))
    else 0
  else 0

def orderCalls : Calls D :=
  { C with ownerExitOne := fun p c v =>
      FirstOne (rowHash σ p c v) ((starts input).start p c) }

theorem carryRead (p : Place) (x : D → Ans) (v : J D p → Ans) :
    ((carryBasis hb C σ).basis input).read p (((layoutDeep D).leaf.place p).install x v) =
      rowHash σ p (ownerCarry hb C p x) v

def orderOwner (one : ∀ q : Query, q.1 = 0 → q ∈ D)
    (p : Place) (x : D → Ans) :
    OwnerFacts (Uo₀ hb (orderCalls C σ input)) p x
```

The high coordinates are in the exterior by upperHiLeaf_le and
hoff_leaf. Therefore the carry and hence the permutation are
unchanged after replacement by install_off. For carryRead evaluate
both sides at q. Outside the domain and off the leaf both are zero.
On the leaf rewrite the permutation by exterior and use fresh at
the permuted coordinate. No assumption of independence of the old
block and the old hash is needed.

Take all fields except issue from OwnerR1.facts at carryBasis. For
issue use OwnerR1.firstExit at that same basis, split and replacement.
Rewrite its hash by carryRead. Rewrite the neighborhood by nb_install.
The two goals are now p = p and the first exit just obtained. Changing
ownerExitOne leaves all four upper projections, rec0 and the carry
definitionally unchanged, including the default on a missing branch.
This supplies fo in PhysicalUniform for these calls. It still requires
matching this chosen owner predicate to actual physical operations,
and constructing the domain and upper calls. A permutation depending
on other exterior coordinates need not factor through the carry.
Two exterior states with equal carry and different permutations on a
two-element row separate them by installing unequal coordinate values.

When combining with ReaderMeasureDescent2752 replace its duplicate
ownerCarry definition by the import of Uniform2752ReaderCarryLog.
The bodies agree definitionally. Keep the one declaration and its
existing high-coordinate proof.
