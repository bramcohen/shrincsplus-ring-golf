# Exact fees through matrix gathering

Use InteriorFold.Bands.Gather with Uniform2752InteriorBandMatrix and
Uniform2752InteriorBandValue open. The gathering pass is used at
every plain, free and forced matrix. This is the first identity of
InteriorJointClosure §3.3.3 including all boundary cases.

```lean
def parts (K : Consts) (M : MatIn) (c : ℕ) : List Entry :=
  let cap := M.slots.foldl (fun p s => p * max K.cost s.fee) 1
  let xs := M.core.flatMap (coreParts K M) ++ M.tail.flatMap (tailParts K M cap)
  ((xs.filter (fun p => p.1 == c)).map (·.2))

def size (M : MatIn) := M.k + if M.book0 then 0 else 1

theorem feesGather (den h : ℕ) (m : Bool) (l : ℕ) (xs : List Entry) :
    fees den h m (gather l xs) =
      if h ≤ l then fees den h m xs else ⟨0,0,0⟩

theorem matrixFees (den h : ℕ) (m : Bool) (K : Consts) (M : MatIn) (c : ℕ) :
    fees den h m ((matrix K M).getD c []) =
      if c < size M ∧ h ≤ M.l then fees den h m (parts K M c) else ⟨0,0,0⟩
```

At a fixed destination, filtering to matching entries leaves fees
unchanged, by the defining recursion. In each nonempty filtered list
fold add6 from its head. Its destination stays that of the head.
For either mark the rates of add6 equal the componentwise sum by
cast of addition and right division of a sum, even at denominator
zero. Induct on the tail with an arbitrary accumulator at this
destination. The folded rates are the original fees. For an empty
list both contributions vanish.

Generalize the outer range to any duplicate-free list of destinations.
If the head differs from h, its optional folded entry is absent or at
that other destination, so it disappears from fees. If the head is h
the tail omits h by uniqueness, and the head contributes exactly the
original fees as just shown. Thus the filtered map contributes those
fees precisely for h in the key list. Specialize to range (l+1).
Lookup in the mapped list of entering counts then gives matrixFees,
using the empty default beyond its length.

The range conditions are essential. For l = 0 a lone positive entry
at h = 1 disappears. With denominator one, unmarked entry
⟨1,1,0,0,0,0,0⟩ has original left fee one and gathered left fee zero.
No support claim for the physical row follows from a dropped entry.
