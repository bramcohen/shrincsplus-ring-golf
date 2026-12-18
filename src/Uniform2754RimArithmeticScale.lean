import Uniform2754RimArithmeticScaleRank
import Uniform2754RimArithmeticScaleContract
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

theorem run_kernel (hs : List ℕ) (u : Cut) (c f i : ℕ) :
    runSlots hs u (fun p _ _ => (kernel p c f i : ℤ)) =
      (32400:ℤ)^(78-c-f) *
        (words.map fun z => (z.2:ℤ) *
          runSlots hs u (fun p _ _ => (coeff p z.1 c f i : ℤ))).sum := by
  simp only [kernel,cast_sum_map,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [run_mul hs u ((32400:ℤ)^(78-c-f))
    (fun p _ _ => (words.map fun z => (z.2:ℤ) * coeff p z.1 c f i).sum)]
  rw [run_sum hs u words (fun z p _ _ => (z.2:ℤ) * coeff p z.1 c f i)]
  have e (z : Word × ℕ) := run_mul hs u (z.2:ℤ) (fun p _ _ => (coeff p z.1 c f i : ℤ))
  simp only [e]

theorem tiny_block {T : Moments} {m : ℤ} (h : Tiny T m)
    (hs : List ℕ) (A : ℕ) (len : hs.length = 4) :
    Tiny (block hs A T) (16 * 13095 * 32400^77 * m) := by
  intro u
  refine ⟨?_,?_,?_⟩
  · simp only [block,contract_zero h,run_zero]
  · simp only [block,contract_alias h,mul_comm _ m]
    rw [run_mul hs u m (fun p _ _ => (kernel p 0 1 1 : ℤ)),run_kernel]
    simp [coeff_alias,run_y]
  · simp only [block,contract_center h,mul_comm _ m]
    rw [run_mul hs u m (fun p _ _ => (kernel p 1 0 1 : ℤ)),run_kernel]
    simp only [coeff_center,run_lose,len,wins_total]
    change m * ((32400:ℤ)^77 * (16 * 13095)) = _
    ring

theorem tiny_earlier :
    Tiny earlier (16 * 13095 * 32400^77 * (16 * 13095 * 32400^77 * (2320 * 1020^77))) :=
  tiny_block (tiny_block tiny_guards [5,4,3,2] 56 rfl) [9,8,7,6] (256-77) rfl

theorem transfer_small :
    transfer 0 0 = 0 ∧ transfer 0 1 = 0 ∧ transfer 1 0 = 272861 / 3071728980000000 := by
  obtain ⟨z,h,c⟩ := tiny_earlier (0,0)
  unfold transfer numerator
  rw [z,h,c]
  decide +kernel

#print axioms tiny_block
#print axioms transfer_small
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
