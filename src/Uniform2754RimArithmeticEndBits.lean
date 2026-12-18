import Uniform2754RimArithmeticScaleQuadFront
import Uniform2754RimArithmeticEndCost

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
open Pool
set_option maxHeartbeats 3500000
set_option maxRecDepth 18000

def signedBits : ℕ → Hist (List Bool)
  | 0 => emit []
  | n+1 => bind [(false,2),(true,-2)] fun b => bind (signedBits n) fun v => emit (b::v)

theorem eval_signedBits (n : ℕ) (g : List Bool → ℤ) :
    eval (signedBits n) g = selections n g := by
  induction n generalizing g with
  | zero => exact eval_emit _ _
  | succ n ih =>
    rw [signedBits,eval_bind]
    simp only [eval_cons,eval_nil,eval_bind,eval_emit,ih,selections]
    ring

theorem side_bits_eq (g : List Bool → ℤ) :
    selections 4 g = eval sidePatterns (fun p => g (bits p)) := by
  have e := sideFront_left (fun p _ => g (bits p)) (fun _ => 0)
  simp only [sideFront,mul_zero,add_zero,run_bits] at e
  exact e.symm

theorem sidePacked_eq (c i : ℕ) (hc : c ≤ 78) :
    centerPacked c i = eval sidePatterns (fun p => (kernel p c 0 i : ℤ)) := by
  rw [centerPacked_eq c i hc,centerKernel,side_bits_eq]
  simp only [kernel_bits]

#print axioms sidePacked_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
