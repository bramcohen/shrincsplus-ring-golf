# Refining a certified Terminal counter at arbitrary age states

This supplies a mixed policy on the actual Terminal walk without
replacing the physical bridge. Use Reuse.Later from
[LightSums](../../src/Uniform2754ChainRadiusProofJointShiftLightSums.lean)
with its opens, after importing only that module. Given a certified
page T and an arbitrary Boolean mask, a kept row performs the true
persistent fullStep recurrence. A dropped row immediately returns the
already paid T value. In particular T = Six.convert W forgets all
three inherited cohorts at dropped rows. Every mask lies between the
exact walk and the existing cap. No recomputation of a dropped row
is needed, provided T was independently certified.

```lean
abbrev AgeMask := ℕ → Bool → Window → Bool
abbrev Pay := Paired.Duty.Numeric.Kernel
def fromPage (C u q m : ℕ) (X : Pay) (i : Bool) (w : Window) :=
  tableStep C u q (fun _ => X) m i w
def hybrid (C u q : ℕ) (F : Pay) (T : Table) (K : AgeMask) : ℕ → Pay
  | 0 => fun i _ w => if K 0 i w then F i true w else T 0 i true w
  | m+1 => fun i _ w => if K (m+1) i w then
      fromPage C u q m (hybrid C u q F T K m) i w
    else T (m+1) i true w

variable {C u q : ℕ} {F : Pay} {T : Table}
theorem page_mono (m : ℕ) (X Y : Pay)
    (le : ∀ a x, tagged q x → X a true x ≤ Y a true x)
    (i : Bool) (w : Window) (hw : tagged q w) :
    fromPage C u q m X i w ≤ fromPage C u q m Y i w
theorem hybrid_cap (ok : TableOK C u q F T) (K : AgeMask)
    (m : ℕ) (hm : m ≤ 6) (i : Bool) (w : Window) (hw : tagged q w) :
    hybrid C u q F T K m i true w ≤ T m i true w
theorem hybrid_ok (ok : TableOK C u q F T) (K : AgeMask) :
    TableOK C u q F (hybrid C u q F T K)
theorem hybrid_refine (ok : TableOK C u q F T) (J K : AgeMask)
    (more : ∀ m i w, J m i w = true → K m i w = true)
    (m : ℕ) (hm : m ≤ 6) (i : Bool) (w : Window) (hw : tagged q w) :
    hybrid C u q F T K m i true w ≤ hybrid C u q F T J m i true w
```

For page_mono unfold fromPage and tableStep, then apply sum_le_sum
and nextTagged, which proves the fullStep successor has legal ages
and marks. In hybrid_cap induct on m generalizing i,w. At zero
split on K and use ok.first or reflexivity. At successor a dropped
row is equality. For a kept row use page_mono with the induction
hypothesis, followed by ok.later. The constant table in fromPage
and the real table reduce definitionally to the same column at m.

For hybrid_ok the seed follows by the same split in the opposite
direction. At successor a kept row is equality. At a dropped row use
page_mono with hybrid_cap followed by ok.later. Now tableBound on
hybrid_ok supplies the lower inequality from walk. For hybrid_refine
induct again. If J drops, use hybrid_cap on K. If J keeps, so does
K. This gives equality at zero and page_mono on the induction
hypothesis at successors. No order assumption on masks across dates
is needed.

Apply to TaggedOK.table ok d of LightSixTransfer for each d. The
uniformly false mask recovers the original count page on the true
lane. The uniformly true mask gives walk on that lane by induction
using nextTagged both ways. In between, all existing coarse page
allowances remain sufficient, hence **0 additional μG**. A finer
quote requires billing the actual hybrid values. The unused false
lane of this table must never replace the direct launch or the now
field. Keep viaRootLe, the original first step and start tickets.
In particular this theorem does not license projecting positive tags
to 2 at high loads, where a separate price was measured in
[FoldReview](FoldReview2752.md).
