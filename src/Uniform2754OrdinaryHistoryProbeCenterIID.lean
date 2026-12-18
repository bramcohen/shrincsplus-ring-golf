import Uniform2754OrdinaryHistoryProbeCenterPhysical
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

def avoid (q : X → ℚ) (U : Finset B) :=
  ∑ x,if ∀ b ∈ U,b ∉ hit x then q x else 0

theorem restrictSet (S R : Finset B) :
    (S \ R).powerset = S.powerset.filter (fun U => ∀ b ∈ U,b ∉ R) := by
  ext U
  simp only [mem_powerset,mem_filter,subset_iff,mem_sdiff]
  grind

theorem iid (q : X → ℚ) (n : ℕ) (S : Finset B) :
    eval hit (List.replicate n q) S =
      ∑ U ∈ S.powerset,(-1:ℚ)^U.card * avoid hit q U ^ n := by
  induction n generalizing S with
  | zero =>
    have g : (∏ _ ∈ S,(1+(-1:ℚ))) = ∑ U ∈ S.powerset,∏ _ ∈ U,(-1:ℚ) := prod_one_add S
    simp only [List.replicate_zero,eval,pow_zero,mul_one]
    simp only [prod_const] at g
    rw [←g]
    by_cases e : S=∅
    · simp [e]
    simp [e,card_ne_zero.mpr (nonempty_iff_ne_empty.mpr e)]
  | succ n ih =>
    rw [List.replicate_succ,eval]
    simp_rw [ih,restrictSet,sum_filter,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro U _
    rw [pow_succ]
    conv => rhs;arg 2;arg 2;unfold avoid
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro x _
    split <;> ring
#print axioms iid
end Signed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
