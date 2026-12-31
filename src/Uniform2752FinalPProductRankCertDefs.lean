import Uniform2752ProductBasis
import Uniform2752FinalPProductEBankDefs

/-!
Statement and proofs; built by the lead before landing.

New module (port of carbon-a1 `Uniform2752FinalPProductRanksDefsV2`, restructured for chunked kernel
checks). Computable definitions only, no theorems. Uniform2752ProductBasis supplies the bank-independent definitions. The sparse-polynomial rank-group check of
`docs/reduction/Uniform2754WorkerThreeRankStep.md` §3-§4 against `sharedEBank`:
* `buildCum4`/`getCum4`: the 4D cumulative word-count tree; `cornersAt sh x0`: the nonzero 4D
  difference corners with first coordinate `x0` (`buildCornersC sh` is their concatenation over
  `x0 < shapeCap sh + 2`);
* `accumStep`/`accumInit`: one corner's contribution to the per-basis center-count towers of
  total and send-shifted polynomials (`accumCornersC` folds it over `buildCornersC`);
* `checkFromAcc sh m kLo kHi acc`: the per-group prefix comparison with `sharedEBank`
  (`checkOneGroup`) for `k ∈ kLo..kHi` on an accumulator; `checkShapeSliceC` applies it to
  `accumCornersC`.
The split lets a certificate check `cornersAt` per `x0` and the fold in chunks against literal
intermediate accumulators, joined by `List.foldl_append`. -/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.RankCert

set_option Elab.async false
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

def checkOneGroup (sh outR k targetM N : ℕ)
    (totBases shfBases : List (List PolyAB)) (kIdx : ℕ) : Bool :=
  let den := 2048 * N * ((16 * N) ^ k) * ((32768 * N) ^ targetM)
  let es := sharedEBank.get (groupIdx sh outR k targetM)
  if !checkEdgesWellFormed es then false
  else
    let b0t := getBasisPoly totBases 0 kIdx
    let b1t := getBasisPoly totBases 1 kIdx
    let b2t := getBasisPoly totBases 2 kIdx
    let b3t := getBasisPoly totBases 3 kIdx
    let b4t := getBasisPoly totBases 4 kIdx
    let b0s := getBasisPoly shfBases 0 kIdx
    let b1s := getBasisPoly shfBases 1 kIdx
    let b2s := getBasisPoly shfBases 2 kIdx
    let b3s := getBasisPoly shfBases 3 kIdx
    let b4s := getBasisPoly shfBases 4 kIdx
    let optRows : Option (List (ℕ × List ℕ)) :=
      if outR == 0 then
        pairPrefs k targetM b0t b0s
      else if outR == 1 then
        pairPrefs k targetM
          (combineRolePoly 1 b0t b1t b2t b3t b4t)
          (combineRolePoly 1 b0s b1s b2s b3s b4s)
      else
        match pairPrefs k targetM (combineRolePoly 2 b0t b1t b2t b3t b4t)
                (combineRolePoly 2 b0s b1s b2s b3s b4s),
              pairPrefs k targetM (combineRolePoly 3 b0t b1t b2t b3t b4t)
                (combineRolePoly 3 b0s b1s b2s b3s b4s),
              pairPrefs k targetM (combineRolePoly 4 b0t b1t b2t b3t b4t)
                (combineRolePoly 4 b0s b1s b2s b3s b4s),
              pairPrefs k targetM (combineRolePoly 5 b0t b1t b2t b3t b4t)
                (combineRolePoly 5 b0s b1s b2s b3s b4s) with
        | some r2, some r3, some r4, some r5 =>
            some (mergeMaxPref (mergeMaxPref r2 r3) (mergeMaxPref r4 r5))
        | _, _, _, _ => none
    match optRows with
    | none => false
    | some rows => rows.all fun pr => checkRowAgainstEdges sh k targetM den es pr.1 pr.2

/-- Master computable slice certificate for shape `sh`, entrant count `targetM`,
    and center counts `k ∈ kLo..kHi` against `sharedEBank`. -/
def checkShapeSlice (sh targetM kLo kHi : ℕ) : Bool :=
  let N := shapeRadix sh
  let (totBases, shfBases) := accumCorners sh targetM kLo kHi
  let outRoles : List ℕ := if sh < 4 || targetM == 0 then [0] else [0, 1, 2]
  (List.range (kHi + 1 - kLo)).all fun kIdx =>
    let k := kLo + kIdx
    outRoles.all fun outR =>
      checkOneGroup sh outR k targetM N totBases shfBases kIdx

/-- The corner fold on the sliced corner list. -/
def accumCornersC (sh targetM kLo kHi : ℕ) : List (List PolyAB) × List (List PolyAB) :=
  (buildCornersC sh).foldl (accumStep sh targetM kLo kHi) (accumInit sh targetM kLo kHi)

/-- The per-group prefix comparison with `sharedEBank` for `k ∈ kLo..kHi` on an accumulator. -/
def checkFromAcc (sh targetM kLo kHi : ℕ) (acc : List (List PolyAB) × List (List PolyAB)) :
    Bool :=
  let N := shapeRadix sh
  let outRoles : List ℕ := if sh < 4 || targetM == 0 then [0] else [0, 1, 2]
  (List.range (kHi + 1 - kLo)).all fun kIdx =>
    let k := kLo + kIdx
    outRoles.all fun outR =>
      checkOneGroup sh outR k targetM N acc.1 acc.2 kIdx

/-- The slice certificate on the sliced corner list. -/
def checkShapeSliceC (sh targetM kLo kHi : ℕ) : Bool :=
  checkFromAcc sh targetM kLo kHi (accumCornersC sh targetM kLo kHi)

end Uniform2754.ChainDetailed.Product.RankCert
