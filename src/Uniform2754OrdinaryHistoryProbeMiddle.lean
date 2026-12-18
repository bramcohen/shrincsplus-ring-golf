import Uniform2754OrdinaryHistoryProbeCensus
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Middle
variable {A B H : Type} [Fintype A] [Fintype B] [Fintype H] [DecidableEq H]
def side (w : A → ℚ) (X : A → H → ℚ) (m : H → ℕ) :=
  ∑ a,w a * ∏ h,X a h ^ m h

def combine (w : A → ℚ) (v : B → ℚ) (X : A → H → ℚ) (Y : B → H → ℚ) (n : ℕ) :=
  ∑ m ∈ piAntidiag (univ : Finset H) n,
    (Nat.multinomial univ m : ℚ) * side w X m * side v Y m

theorem split (w : A → ℚ) (v : B → ℚ) (X : A → H → ℚ) (Y : B → H → ℚ) (n : ℕ) :
    (∑ a,∑ b,w a * v b * (∑ h,X a h * Y b h)^n) = combine w v X Y n := by
  have e (a : A) (b : B) :
      w a * v b * (∑ h,X a h * Y b h)^n =
        ∑ m ∈ piAntidiag (univ : Finset H) n,
          (Nat.multinomial univ m : ℚ) * (w a * ∏ h,X a h ^ m h) * (v b * ∏ h,Y b h ^ m h) := by
    rw [Finset.sum_pow_eq_sum_piAntidiag,mul_sum]
    apply sum_congr rfl
    intro m _
    simp only [mul_pow,prod_mul_distrib]
    ring
  simp_rw [e]
  simp_rw [sum_comm (s:=univ (α:=B)) (t:=piAntidiag (univ : Finset H) n)]
  rw [sum_comm,combine]
  apply sum_congr rfl
  intro m _
  simp only [side,mul_sum,sum_mul]
  rw [sum_comm]

#print axioms split
end Middle
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
