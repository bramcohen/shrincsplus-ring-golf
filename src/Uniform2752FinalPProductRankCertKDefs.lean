import Uniform2752FinalPProductRankCertCore
import Uniform2752FinalPProductRankCertDefs
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.RankCert
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option synthInstance.maxSize 1024
def shfFinish (Bs F targetM kLo : ℕ) : ℕ → List ℤ → List PolyAB
 | _, [] => []
 | i, v :: r =>
     (if kLo + i == 0 then [] else filterActiveAB (kLo + i + targetM) 1 (decodeK Bs F 0 v)) ::
      shfFinish Bs F targetM kLo (i + 1) r
def finishK (Bt Bs targetM kLo kHi : ℕ) (acc : List (List ℤ) × List (List ℤ)) :
    List (List PolyAB) × List (List PolyAB) :=
 (acc.1.map fun tw => tw.map (decodeK Bt (16 * (targetM + kHi) + 1) 0),
  acc.2.map (shfFinish Bs (16 * (targetM + kHi) + 1) targetM kLo 0))
def checkFromStK (Bt Bs sh targetM kLo kHi : ℕ) (s : StK) : Bool :=
 decide (2 * s.2.1 < 2 ^ Bt) && decide (2 * s.2.2 < 2 ^ Bs) &&
 checkFromAcc sh targetM kLo kHi (finishK Bt Bs targetM kLo kHi s.1)
def accumCornersK (Bt Bs sh targetM kLo kHi : ℕ) : StK :=
 (buildCornersC sh).foldl
  (stepK (Int.ofNat (2 ^ Bt)) (Int.ofNat (2 ^ (16 * Bt))) (Int.ofNat (2 ^ Bs))
    (Int.ofNat (2 ^ (16 * Bs))) sh targetM kLo kHi) (initK sh targetM kLo kHi)
def checkShapeSliceK (Bt Bs sh targetM kLo kHi : ℕ) : Bool :=
 checkFromStK Bt Bs sh targetM kLo kHi (accumCornersK Bt Bs sh targetM kLo kHi)
end Uniform2754.ChainDetailed.Product.RankCert
