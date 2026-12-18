import Alias29PinTally
namespace Short2755.Primary.RootGame.Alias29.PhysicalRanks
open Finset Contacts
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
def terminalCharge (x y : Site) (a b : Column) : ℕ :=
  if GuardT (realize x a) (realize y b) then 1 else 0
theorem terminalFixed (x y : Site) (u v : Bool) :
    (∑ a : Column, ∑ j : Rank, terminalCharge x y a (u,v,j)) ≤ 34070 := by
  rw [← rankT]
  simp_rw [Fintype.sum_prod_type]
  rw [sum_comm]
  simp_rw [show ∀ c : Bool, (∑ b : Bool, ∑ i : Rank, ∑ j : Rank,
    terminalCharge x y (b,c,i) (u,v,j)) =
    ∑ i : Rank, ∑ b : Bool, ∑ j : Rank, terminalCharge x y (b,c,i) (u,v,j)
    from fun _ => sum_comm]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [sum_comm]
  simp_rw [show ∀ b : Bool, (∑ c : Bool, ∑ j : Rank, terminalCharge x y (b,c,i) (u,v,j)) =
    ∑ j : Rank, ∑ c : Bool, terminalCharge x y (b,c,i) (u,v,j) from fun _ => sum_comm]
  rw [sum_comm]
  exact sum_le_sum fun j _ => bitsT x y u v i j
theorem terminalRate (x y : Site) :
    (∑ b : Column, ∑ a : Column, terminalCharge x y a b) ≤ 4*34070 := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (α₂:=Rank)]
  simp only [Fintype.sum_bool]
  have h (u v : Bool) : (∑ j : Rank, ∑ a : Column, terminalCharge x y a (u,v,j)) ≤ 34070 :=
    sum_comm.trans_le (terminalFixed x y u v)
  exact (add_le_add (add_le_add (h true true) (h true false)) (add_le_add (h false true) (h false false))).trans (by decide)
theorem terminalAverage (x y : Site) :
    ((∑ b : Column, ∑ a : Column, terminalCharge x y a b : ℕ) : ℚ) /
      (Fintype.card Column : ℚ)^2 ≤ 6814/13005/4 := by
  rw [cardColumn]
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (terminalRate x y)) (by positivity)).trans
    (by norm_num)
#print axioms terminalAverage
end
end Short2755.Primary.RootGame.Alias29.PhysicalRanks
