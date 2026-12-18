import Uniform2754CallsFixedRun
import Uniform2754CallsMaskedNext
namespace Uniform2754.Calls.Fixed
open Hypertree (State Instructions TopTable Policy topCalls common_top)
open Sharp (U)
open Uniform2754.Signing (signs)
open ShrincsGolfCandidate.Match Finset BigOperators
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 20480
set_option maxRecDepth 12000
variable {H : Type} {addr : Layout}

theorem uniformBound (d : ℕ → ℕ → State H → Instructions H addr)
    (locality : ∀ n j h a k,LocalNext (d n j h) a k)
    (n : ℕ) (h : State H) :
    (𝔼 w,fixedRun d n 0 h w) ≤ (U 0 : ℝ) := by
  rw [← mix_law addr (h.past 0) (fixedRun d n 0 h),ex_prod]
  exact (ex_le_ex (fun z => fixedBound d locality n 0 (by decide) h z)).trans
    (le_of_eq (by rw [Fintype.expect_const]))

theorem fixedSigner (d : Policy H addr)
    (locality : ∀ o n j h a k,LocalNext (d o n j h) a k)
    (n : ℕ) (initial : TopTable → State H) :
    (𝔼 o, R ^ topCalls o * R * (𝔼 w,fixedRun (d o) n 0 (initial o) w)) < (2:ℝ)^16 := by
  have hr := zero_le_one.trans rate_one
  have hp : 0 ≤ (U 0 : ℝ) :=
    Rat.cast_nonneg.mpr (zero_le_one.trans (Sharp.bound.1 0 (by decide)))
  calc
    _ ≤ 𝔼 o, R ^ topCalls o * R * (U 0 : ℝ) :=
      ex_le_ex fun o => mul_le_mul_of_nonneg_left (uniformBound (d o) (locality o) n (initial o))
        (mul_nonneg (pow_nonneg hr _) hr)
    _ = (𝔼 o, R ^ topCalls o) * R * (U 0 : ℝ) := by rw [expect_mul,expect_mul]
    _ ≤ (Signing.z 0 : ℝ) * (Alt131.ZR : ℝ) * (U 0 : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul common_top Alias29.Signing.rate_le hr
        (Rat.cast_nonneg.mpr (zero_le_one.trans signs.2.2.2.2.2.2.2))) hp
    _ < _ := by
      have k : Signing.z 0 * Alt131.ZR * U 0 < 2^16 :=
        Sharp.bound.2.2.2.1.trans Sharp.bound.2.2.2.2
      exact_mod_cast k

#print axioms fixedSigner
end
end Uniform2754.Calls.Fixed
