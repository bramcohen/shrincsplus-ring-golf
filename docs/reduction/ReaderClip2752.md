# Restrict the five remaining FullLow triangles

W21.75 builds on W21.74 at 866153e49 and the same source
1430b5574. Keep the global upper bound even though equality
is proved on a smaller domain.

~~~lean
namespace Uniform2754.ChainDetailed.Product
open Short2755.Primary.RootGame.Alias29

def clipTop (s : ℕ) : ℕ := if s = 2 then 26 else 27

theorem clip_use (q u b k m : ℕ)
    (hu : (u = 16 ∧ q ≤ 27) ∨ (u = 32 ∧ q ≤ 26))
    (hk : k ≤ q) (hm : m ≤ q - k) :
    k + m ≤ clipTop (Uniform2754.Small.Packed.shape u b)

def clipRows (depth : ℕ) (kt : KeyTree) (c : Bool × IntTree)
    (fl : Uniform2754.Small.Packed.Low) (s : ℕ) : Bool :=
  KeyTree.wf depth kt && c.1 &&
    (List.range (clipTop s + 1)).all fun k =>
      let t := scaleTreeCenter k depth kt c.2
      (List.range (clipTop s + 1 - k)).all fun m =>
        bounded768 (fl s k m) (k+m) &&
          (IntTree.eval (polyEntrant768 m) depth kt t ==
            (lift768 (fl s k m) (k+m) : ℤ))

theorem clip_eq {s depth : ℕ} (hs : s < 6)
    {p : Uniform2754.Small.Packed.Dense.Plane}
    (hp : Reentry.ChainBins.Spill.checkedPlane s p = true)
    {kt : KeyTree} {fl : Uniform2754.Small.Packed.Low}
    (hr : clipRows depth kt
      (collapsePlane depth kt (planeSide s) p) fl s = true)
    {k m : ℕ} (hk : k + m ≤ clipTop s) {i : ℕ} (hi : i ≤ k + m) :
    Reentry.ChainBins.Spill.template s k m i = fl s k m i
end Uniform2754.ChainDetailed.Product
~~~

## Proof and integration

In clip_use, k+m ≤ q. At width 16 the block cases give
0, 1, 4 or 5 and hence top 27. At width 32 either top
suffices. These caps follow from isProductCell with q=i.val+1.
In both checkBlockStep and checkCellRadii the k range
implies hk. In survivorTotals and the radius loop the m range
then gives hm. The hypotheses cover all 40 Product cells.
Using 25 at shape 2 would omit k=0, m=26 in the width 32,
load 26 radius loop. Do not use that cap on this baseline.

For clip_eq put C = clipTop s. Extract the two collapse
conditions and row checks from hr. Use collapsePlane_eval.
The two List.all specializations are legal since k < C+1
and m < C+1-k by hk. Extract the limb bound and evaluation
equation. Rewrite the latter with scaleTreeCenter_eval,
the plane evaluation from collapsePlane_eval, planeSide_eq_side,
plane_eq768 and histSigned as at ScalarV2 lines 798–804.
Use unique768 at hi, supplying the extracted bound and
templateBound28 with hk.trans (C ≤ 28). No induction on
the missing rows is needed.

Change the first test of fullLow to natLeBool (k+m) (clipTop s).
Return R768 if this test fails. For a passing test keep the old
index guard returning zero on failure and the W21.74 branches
on success. Thus every valid index either uses clip_eq, or
is dominated by templateBound28 on shape 3 or above the cap.
All Product lookups retain their original values by clip_use.
Use the same 29 stride and triRank28. Shorten the two builder
ranges to C+1 and C+1-k, retaining the shape 0 special case.
No aliases arise since these are subsets of the old ranges.
The compressed W21.65–66 checks use the same triangle even
when swapping k and m.

## Replay and price

Run python3 -I -B docs/reduction/scripts/ReaderClip2752.py.
It verifies all five original W21.71 digests first in each
shape and prints the retained signed stream digests in the
same order. Output SHA-256 including LF
d97fdbc80a1508e61fbbdf9d4b9638d9d2a41be98a5f0ddbe8ca6bd4ba3c3fbd.

| Shape | Rows kept | Limbs kept | Outer terms before | Outer terms kept |
|---|---:|---:|---:|---:|
| 0 | 406 | 7714 | 28 | 27 |
| 1 | 406 | 7714 | 3248 | 3024 |
| 2 | 378 | 6930 | 23548 | 20358 |
| 4 | 406 | 7714 | 373694 | 348782 |
| 5 | 406 | 7714 | 336719 | 314272 |

This drops 173 of 2175 rows. Count only the outer terms.
Multiply each original body cost by the removed term count
divided by the original ungrouped count in W21.65–66, then
by 1/2 for shapes 0–2 and 4/9 for shapes 4 and 5 (two thirds
attributable, two thirds left after W21.71). Total 15.470344
CPU seconds. Allow 5.470344 seconds and 5000 bytes for the
new guard and adapters. Sensitivity −10 CPU seconds, 0 μG.
If the cap fails to reduce cheaply under kernel replay, the
guard alone could consume the gain. No measured Lean credit.
