import Uniform2754ChainBinsShared
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
open Uniform2754.Small.Digits
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000

theorem zeroRoleProduct (u b k t m : ℕ) (v : Uniform2754.ChainMask.Quad) (on : Bool) :
    product9 (k+(t+1)) on (nine u b 0 m v) k (t+1) 0 =
    product9 (k+(t+1)) on (nine u b 0 m v) k t 1 := by
  simp only [product9,nine,pow_succ,pow_zero,one_mul,mul_one,mul_assoc]

theorem zeroRole (u b k t : ℕ) :
    Uniform2754.Small.Digits.result u b k (t+1) 0 0 =
    Uniform2754.Small.Digits.result u b k t 1 0 := by
  have e (m : ℕ) (d : Bool) : side u b k (t+1) 0 0 m d = side u b k t 1 0 m d := by
    have v : maskValue u b k (t+1) 0 0 m d = maskValue u b k t 1 0 m d := by
      funext x y z w
      simp only [maskValue,Nat.add_zero,zeroRoleProduct]
    rw [side,side,v]
  simp only [Uniform2754.Small.Digits.result,e]

theorem fusedPlain (u b k t : ℕ) :
    Uniform2754.Small.Digits.result u b k (t+1) 0 0 =
      scan b (sharedFused u b k t 1 0) := by
  rw [zeroRole,sharedFusedEq _ _ _ _ _ _ (Or.inl rfl)]

#print axioms fusedPlain
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
