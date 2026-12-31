import Uniform2752InteriorJointTailEmit
import Uniform2752InteriorJointPiecePay

/-! JointTailEmit2752, normalized prices. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Dated
open Uniform2752InteriorBandMatrix Uniform2752InteriorBandCore Uniform2752InteriorBandCore.Exact
open Short2755.Primary.RootGame.Alias29.Paths
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

def tailCharge (den D mass0 H x y : ℕ) : Pair :=
  ⟨scaled (D*den) (x*mass0*H),scaled (D*den) (y*mass0*H)⟩

theorem tailNormalize (den D mass0 H x y U : ℕ) (hd : 0 < den) (hp : 0 < D)
    (pay : (x+y)*mass0*H ≤ U*D) :
    let p := tailCharge den D mass0 H x y
    p.left+p.right ≤ scaled den U := by
  dsimp only [tailCharge,scaled]
  rw [← add_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have h := Nat.mul_le_mul_right den pay
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc U D den] at h
  exact_mod_cast h

theorem tailFits (den n j : ℕ) (mark : Bool) (A : MatIn)
    (K : Uniform2752InteriorBandCore.Consts) (T : TailIn) (M : MaskIn)
    (b c m h t : ℕ) (ht : t ≤ 1) (hf : M.force ≤ 4)
    (hd : tailDiv K T c m (forced M) ∣ K.mass)
    (side : ℕ → Bool) (price : ℕ → ℕ)
    (le : ∀ i, price i ≤ matrixCap A * (A.sites.foldl max 0 - mk.u * min c T.k)^m)
    (pos : 0 < den)
    (hp : 0 < radix b ^ (c+m+forced M+1) * tailDiv K T c m (forced M)) :
    let D := radix b ^ (c+m+forced M+1) * tailDiv K T c m (forced M)
    let sums := sideSum h (population M b c m) side price
    let z := tailCharge den D K.mass (K.ratio^(h-T.l)) (sums false 0) (sums true 0)
    Fits (atKey n j mark (min c T.k) (min h T.l) t z)
      (localFee den n j mark (tailParts mk A (matrixCap A)
        (min c T.k,min h T.l,t,[(m,tailWeight K T M c m h)]))) := by
  intro D sums z
  apply tailPiece den n j mark A _ _ t _ z ht
  · dsimp only [z,tailCharge,scaled]; positivity
  · dsimp only [z,tailCharge,scaled]; positivity
  · have pay := tailPayment K T M b c m h (matrixCap A)
      (A.sites.foldl max 0 - mk.u * min c T.k) hf hd side price le
    simp only [tailEval,List.foldl_cons,List.foldl_nil,Nat.zero_add]
    exact tailNormalize den D K.mass (K.ratio^(h-T.l)) (sums false 0) (sums true 0)
      _ pos hp pay

#print axioms tailNormalize
#print axioms tailFits
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Dated
