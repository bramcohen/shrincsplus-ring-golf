import Uniform2752InteriorJointRawWindow
import Uniform2752InteriorJointTailFits

/-! Pay for an exact two-color tail count directly, without a sideSum conversion. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Dated
open Uniform2752InteriorBandMatrix Uniform2752InteriorBandCore
open Uniform2752InteriorBandCore.Exact
open Short2755.Primary.RootGame.Alias29.Paths
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

theorem tailCountsFits (den n j : ℕ) (mark : Bool) (A : MatIn)
    (K : Uniform2752InteriorBandCore.Consts) (T : TailIn) (M : MaskIn)
    (b c m h t quiet loud : ℕ) (ht : t ≤ 1)
    (count : quiet + loud ≤ radix b ^ (c + m + forced M + 1) *
      (tailPoly M c m).getD h 0)
    (hd : tailDiv K T c m (forced M) ∣ K.mass)
    (pos : 0 < den)
    (hp : 0 < radix b ^ (c + m + forced M + 1) *
      tailDiv K T c m (forced M)) :
    let D := radix b ^ (c + m + forced M + 1) * tailDiv K T c m (forced M)
    let p := A.sites.foldl max 0 - mk.u * min c T.k
    let x := quiet * matrixCap A * p ^ m
    let y := loud * matrixCap A * p ^ m
    let z := tailCharge den D K.mass (K.ratio ^ (h - T.l)) x y
    Fits (atKey n j mark (min c T.k) (min h T.l) t z)
      (localFee den n j mark (tailParts mk A (matrixCap A)
        (min c T.k, min h T.l, t, [(m, tailWeight K T M c m h)]))) := by
  intro D p x y z
  apply tailPiece den n j mark A _ _ t _ z ht
  · dsimp only [z, tailCharge, scaled]
    positivity
  · dsimp only [z, tailCharge, scaled]
    positivity
  · have le : x + y ≤
        radix b ^ (c + m + forced M + 1) *
          (tailPoly M c m).getD h 0 * matrixCap A * p ^ m := by
      dsimp only [x, y]
      calc
        quiet * matrixCap A * p ^ m + loud * matrixCap A * p ^ m =
            (quiet + loud) * matrixCap A * p ^ m := by ring
        _ ≤ (radix b ^ (c + m + forced M + 1) *
            (tailPoly M c m).getD h 0) * matrixCap A * p ^ m := by
          exact Nat.mul_le_mul_right (p ^ m)
            (Nat.mul_le_mul_right (matrixCap A) count)
        _ = _ := by rfl
    have pay := payCombined x y (matrixCap A) p m
      (radix b ^ (c + m + forced M + 1))
      ((tailPoly M c m).getD h 0)
      (tailDiv K T c m (forced M)) K.mass (K.ratio ^ (h - T.l)) hd le
    simp only [tailEval, List.foldl_cons, List.foldl_nil, Nat.zero_add]
    exact tailNormalize den D K.mass (K.ratio ^ (h - T.l)) x y
      _ pos hp pay

#print axioms tailCountsFits
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Dated
