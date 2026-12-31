# FullLow without stored key trees or separate survivor checks

Import Uniform2752ProductTail and the six Uniform2754ChainBinsPlane
modules. Open Uniform2754.ChainDetailed.Product, Uniform2754.Small.Packed,
Short2755.Primary.RootGame.Alias29 and Reentry.ChainBins.Spill. Retain
the checked planes already used by the old proof. This removes the
separate FullLow key lists, bank and per-center proof obligations
when clients take the generated low function.

```lean
def keys (L : Nat) (p : Dense.Plane) :=
  let codes := (List.range L).flatMap fun x =>
    (List.range L).flatMap fun y =>
      (List.range (L*L)).filterMap fun i =>
        let c := Dense.slot (p x y) i
        if c = 0 then none else some (c % 2^72)
  ((codes.mergeSort (fun a b => decide (a ≤ b))).eraseReps).toArray

def tree (A : Array Nat) : Nat → Nat → KeyTree
  | 0, i =>
    let c := A[i]?.getD 0
    .leaf (Profile.part c 0) (Profile.part c 1) (Profile.part c 2) (Profile.part c 3)
  | d+1, i =>
    let j := i + 2^d
    .node (A[j]?.getD (2^72)) (tree A d i) (tree A d j)

def sums (L : Nat) (p : Dense.Plane) (d : Nat) (K : KeyTree) : Nat → Nat → Int :=
  let C := collapsePlane d K L p
  if KeyTree.wf d K && C.1 then
    fun k =>
      let T := scaleTreeCenter k d K C.2
      fun m => IntTree.eval (polyEntrant768 m) d K T
  else fun k m => evalPlane768 L k m p

theorem sums_eq (L : Nat) (p : Dense.Plane) (d : Nat) (K : KeyTree) (k m : Nat) :
    sums L p d K k m = evalPlane768 L k m p

def generate (s : Nat) (p : Dense.Plane) :=
  let L := Dense.side s
  let A := keys L p
  let d := Nat.log2 (2*A.size-1)
  let read := sums L p d (tree A d 0)
  fun k m =>
    let z := (read k m).toNat
    fun i => _root_.Alias29.Radix.unpack R768 z i

theorem generate_eq (s : Nat) (p : Dense.Plane) (ok : checkedPlane s p = true)
    (k m i : Nat) (hk : k+m ≤ 28) (hi : i ≤ k+m) :
    generate s p k m i = template s k m i
```

Only nonzero codes need leaves. A split tests the first key on its
right, with sentinel 2^72 beyond the end. The list is sorted and
adjacent repetitions removed. The depth is the least d with
2^d ≥ size, including an empty dictionary at depth zero. **No
correctness assumption on this generator is needed.** If either
tree check fails use the original plane evaluation. On success
collapsePlane_eval gives the integer-tree invariant and equality of
the two evaluations. Rewrite scaleTreeCenter_eval and use that equality.
This reasoning works even if keys collide or padding changes.

By plane_eq768 and histSigned the resulting signed integer equals
Σ_{i≤k+m} template(s,k,m,i) · R768^i. This is a cast of a natural
number, so toNat loses nothing, even though partial sums can be
negative. Use Radix.extract on that natural encoding and
templateBound28 at every digit. Never round, discard signs or
extract before the complete sum.

```lean
def plane : Nat → Dense.Plane
  | 0 => Dense.S0.data
  | 1 => Dense.S1.data
  | 2 => Dense.S2.data
  | 3 => Dense.S3.data
  | 4 => Dense.S4.data
  | _ => Dense.S5.data

def low : Low := fun s => generate s (plane s)

theorem low_ok (s : Nat) (hs : s < 6) (k m : Nat) (hk : k+m ≤ 28)
    (i : Nat) (hi : i ≤ k+m) :
    template s k m i ≤ low s k m i
```

Split the six shape values, apply plane0 through plane5 and use
generate_eq in reverse. Thus low_ok supplies the template premise
of fullRadius_of_cellScalar and scalarRootBound_of_cellScalar.
Use generated_ok with this low function for the cell premise.
The method preserves the exact scalar template, with no additional
charge. The fallback is a correctness guarantee. It does not show
the fast path reduces cheaply. In particular cache the plane
collapse above all (k,m) and cache every signed sum above its digit
reads when choosing a concrete implementation.
