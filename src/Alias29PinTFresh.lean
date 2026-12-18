import Alias29PinTMenu
namespace Short2755.Primary.RootGame.Alias29.PhysicalRanks
open Finset Contacts
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
theorem freshFixed (y : Site) (u v : Bool) :
    (∑ x ∈ univ.erase y, ∑ a : Column, ∑ j : Rank,
      terminalCharge x y a (u,v,j)) ≤ 3*34070 := by
  let s := (origins y u v).erase y
  rw [← sum_subset (show s ⊆ univ.erase y from erase_subset_erase y (subset_univ _))]
  · exact (sum_le_sum (s:=s) fun x _ => terminalFixed x y u v).trans (by
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (originBound y u v))
  intro x hx ne
  apply sum_eq_zero
  intro a _
  apply sum_eq_zero
  intro j _
  rw [terminalCharge,if_neg]
  intro h
  exact ne (mem_erase.mpr ⟨(mem_erase.mp hx).1,inOrigins (x:=x) (y:=y) (a:=a) (b:=(u,v,j)) h⟩)
theorem freshRate (y : Site) :
    (∑ x ∈ univ.erase y, ∑ b : Column, ∑ a : Column, terminalCharge x y a b) ≤ 12*34070 := by
  have h (u v : Bool) : (∑ j : Rank, ∑ x ∈ univ.erase y, ∑ a : Column,
      terminalCharge x y a (u,v,j)) ≤ 3*34070 := by
    rw [sum_comm]
    simp_rw [show ∀ x : Site, (∑ j : Rank, ∑ a : Column, terminalCharge x y a (u,v,j)) =
      ∑ a : Column, ∑ j : Rank, terminalCharge x y a (u,v,j) from fun _ => sum_comm]
    exact freshFixed y u v
  rw [sum_comm,Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (α₂:=Rank)]
  simp only [Fintype.sum_bool]
  exact (add_le_add (add_le_add (h true true) (h true false))
    (add_le_add (h false true) (h false false))).trans (by decide)
#print axioms freshRate
end
end Short2755.Primary.RootGame.Alias29.PhysicalRanks
