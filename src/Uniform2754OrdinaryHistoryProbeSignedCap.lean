import Uniform2754OrdinaryHistoryProbeSignedMono
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Signed
variable {X B : Type} [Fintype X] [DecidableEq B]
variable (hit : X → Finset B) (d : X)

def signed [DecidableEq X] (u : X → ℚ) (M b : ℚ) (x : X) :=
  b * u x + if x=d then M-b else 0

variable [DecidableEq X]
theorem total (u : X → ℚ) (one : ∑ x,u x=1) (M b : ℚ) :
    ∑ x,signed d u M b x = M := by
  simp [signed,sum_add_distrib,←mul_sum,one]

theorem above {p u : X → ℚ} {M b : ℚ} (low : ∀ x,0 ≤ p x) (one : ∑ x,u x=1)
    (mass : ∑ x,p x ≤ M) (cap : ∀ x,x ≠ d → p x ≤ b*u x) :
    Lift d p (signed d u M b) := by
  refine ⟨low,?_,?_⟩
  · rw [total d u one]
    exact mass
  intro x h
  simpa [signed,h] using cap x h

theorem goodCap {u : X → ℚ} {M b : ℚ} {n : ℕ} (dark : hit d=∅)
    (low : ∀ x,0 ≤ u x) (one : ∑ x,u x=1) (b0 : 0 ≤ b)
    (support : ∀ S : Finset B,S.card ≤ n →
        b * (∑ x, if ∀ q ∈ S,q ∉ hit x then 0 else u x) ≤ M) :
    Good hit d n (signed d u M b) := by
  constructor
  · intro x hx
    simpa [signed,hx] using mul_nonneg b0 (low x)
  intro S hs
  have v := sub_nonneg.mpr (support S hs)
  rw [←total d u one M b,mul_sum,←sum_sub_distrib] at v
  refine v.trans (le_of_eq ?_)
  apply sum_congr rfl
  intro x _
  by_cases hx : x=d
  · simp [hx,dark]
  simp only [signed,if_neg hx,add_zero]
  split <;> simp

#print axioms goodCap
end Signed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
