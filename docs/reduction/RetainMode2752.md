# A projected walk with both incoming flags

Use the actual slicedRoll and its two Bool arguments. The first
records the incoming bit and the second distinguishes continuation
from a fresh start. Use the opens of Uniform2754ChainRadiusProofJointShiftLightWalk,
open Uniform2752.RetainMajorant, and work in Radius.Reuse.Later
with Uniform2752RetainInvoice at 323a9ce1b.

```lean
def bitCost (C u b q : ℕ) (st : BitState) (i j : Bool)
    (F : Bool → Bool → BitState → ℕ) (n : ℕ) :=
  let w := installedWindow st.toWindow
  if st.k+st.x+n ≤ q then
    (den u b)^(q-n) * (16*radix b)^(q-(st.k+n)) *
      ∑ s ∈ range (st.k+n+1), ∑ h : Bool, ∑ t : Fin 4,
        slicedBill C u b q w i j (incomingWord u b q w) n s h t *
          F h true (st.step q (st.k+n) s (if s=st.k+n then 0 else t.val))
  else 0

def modeRoll (C u q : ℕ) (G : Paired.Duty.Numeric.Kernel) :
    ℕ → Bool → Bool → BitState → ℕ
  | 0, i, j, st => G i j (installedWindow st.toWindow)
  | m+1, i, j, st => ∑ n ∈ range (q+1),
      bitCost C u (7-(m+1)) q st i j (modeRoll C u q G m) n

theorem mode_upper (C u q : ℕ) (G : Paired.Duty.Numeric.Kernel)
    (endLe : ∀ i j w, ValidTags w →
      G i j (installedWindow w) ≤ G i j (installedWindow (bitLift w)))
    (m : ℕ) (i j : Bool) (w : Uniform2752.RetainMajorant.Window) (hw : ValidTags w) :
    slicedRoll C u q G m i j (installedWindow w) ≤
      modeRoll C u q G m i j (BitState.ofWindow w)
```

Induct over m generalizing both bits and w. At zero rewrite
ofWindow_toWindow and use endLe. At a successor expand slicedPass
and both costs. The guards, both powers, and all ranges agree
definitionally. Use sum_le_sum and Nat.mul_le_mul. For slicedBill
the two slicedWord factors coincide since k,i,j match. Compare each
incomingWord by rewriting ofWindow_toWindow, then using
JoinedAge.Gate.word_eq backwards and joinedWord_le_bitLift.
For the child take s ≤ w.k+n by mem_range. Use validTags_fullStep
with t.isLt. The physical fullStep commutes definitionally with
installedWindow. Rewrite ofWindow_fullStep in the induction
hypothesis to get exactly the projected child. There is no comparison
between modes. In particular h is passed to the next call unchanged.

Specialize G to fun i _ w => WideFinal.invoice C R a q d i false w.
The endLe premise is fee_bit with hb=i.toNat, by cases i. The
same argument works with true in the last flag. Compose with
walkEq when C ≤ 8, u ≤ 64, q ≤ 28 and the original count window
is valid. This handles the ordinary backward walk. For the launch
sum use linearity on starts before young combines the 0/1 input
tags, as in FoldReview2752. The projected starting third tag may
be 2, outside that optimized input representation.
