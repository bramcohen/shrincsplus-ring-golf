import Uniform2754OrderedStopSelect
import Uniform2754ChainRepairSettlement
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Contacts Batch Paths Finset Reentry.Partial Reentry.Partial.Flex Reentry.Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000

namespace Stopping
variable {g d : ℕ} {a w : Path} {X I : Type} [Fintype I] [DecidableEq I]

open PhysicalRanks

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins

def portion (i : I) (G d : ℕ) (s : I → Status) :=
  avg (selectedPay (pick i G d) true (Post.forced (fun _ _ => 1) s) s)

theorem payFactor (s : I → Status) (W : I → Bool → ℚ)
    (k : Bundle8 I) (ok : k ∈ ledger8 s) :
    pay (Post.forced W s) k =
      (∏ j, W j (!(s j).live)) * pay (Post.forced (fun _ _ => 1) s) k := by
  rw [pay,pay,mul_left_comm,←prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro j _
  by_cases m : j ∈ k.1
  · have e := ((mem_filter.mp ok).2.2 j).2.2.1 m
    simp [Post.forced,m,e]
  cases e : (s j).live <;> simp [Post.forced,m,e]

theorem portionFactor (s : I → Status) (W : I → Bool → ℚ) (i : I) (G d : ℕ) :
    avg (selectedPay (pick i G d) true (Post.forced W s) s) =
      (∏ j, W j (!(s j).live)) * portion i G d s := by
  rw [portion,←avgTimes]
  apply congrArg avg
  funext R
  unfold selectedPay
  rw [mul_sum]
  apply sum_congr rfl
  intro k hk
  rw [payFactor s W k (mem_filter.mp hk).1,mul_left_comm]

theorem portionNN (i : I) (G d : ℕ) (s : I → Status) : 0 ≤ portion i G d s := by
  unfold portion avg
  refine div_nonneg (sum_nonneg fun R _ => ?_) (Nat.cast_nonneg _)
  exact sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (payNN
    (fun j b => by unfold Post.forced;split <;> norm_num) k)

theorem portionTotal (i : I) (G : ℕ) (s : I → Status) :
    ∑ d ∈ range (G+1), portion i G d s =
      table8 (Flex.centers s).card (Flex.others s).card := by
  unfold portion
  rw [total,←compute,Post.total]
  simp
#print axioms portionFactor
#print axioms portionNN
#print axioms portionTotal
end Stopping
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
