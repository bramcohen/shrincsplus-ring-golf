import SignHT3HeapRoute

/-! The suffix of a signer route below a given heap index. A bottom-up
step recovers the leading direction. At indices 2 and 3 this identifies
the full abstract route for one of the 412 leaf rows. -/
namespace Alias29.U2752.Signer.Scan.HT3.Opening
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.Images.FieldTree (Node)
open Alias29.Images.FieldTree.Sr (VT)
open Uniform2752.Visit.HT3 (OpenScan route route_top)
open Alias29.U2752.Top (Top2752)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

def TipRoute (i : Nat) (bs : List Bool) : Prop :=
  ∃ r < 412, ∃ j ≤ top r, node r j = i ∧ trail r j = bs

variable {r i j : Nat} {bs : List Bool}

private theorem next (r j : Nat) :
    trail r (j+1) = (leaf r).testBit j :: trail r j := by
  rw [trail,List.range_succ,List.reverse_append,List.reverse_singleton,
    List.singleton_append,List.map_cons]
  rfl

private theorem turn_bit (r j : Nat) :
    (leaf r).testBit j = decide (node r j % 2 = 1) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rfl

theorem TipRoute.tip (lo : 412 ≤ i) (hi : i < 824) : TipRoute i [] := by
  by_cases short : i < 512
  · refine ⟨i-100,by omega,0,Nat.zero_le _,?_,rfl⟩
    rw [node,pow_zero,Nat.div_one,leaf,if_neg (by omega)]
    omega
  refine ⟨i-512,by omega,0,Nat.zero_le _,?_,rfl⟩
  rw [node,pow_zero,Nat.div_one,leaf,if_pos (by omega)]
  omega

theorem TipRoute.parent (lo : 2 ≤ i) (bit : Bool)
    (a : TipRoute (if bit then 2*i+1 else 2*i) bs) : TipRoute i (bit :: bs) := by
  obtain ⟨r,hr,j,hj,atChild,rfl⟩ := a
  have range : 2*i ≤ node r j ∧ node r j ≤ 2*i+1 := by
    rw [atChild]
    split <;> omega
  have more : j < top r := by
    by_contra bad
    have eq : j = top r := by omega
    rw [eq,root_index hr] at range
    split at range <;> omega
  have split := node_split r j
  unfold left at split
  refine ⟨r,hr,j+1,more,by omega,?_⟩
  rw [next,turn_bit]
  cases bit <;> simp [atChild]

theorem TipRoute.step (a : TipRoute i bs) (hi : i < 412) :
    ∃ cs, (bs = false :: cs ∧ TipRoute (2*i) cs) ∨
      (bs = true :: cs ∧ TipRoute (2*i+1) cs) := by
  obtain ⟨r,hr,j,hj,h,rfl⟩ := a
  cases j with
  | zero =>
    rw [node,pow_zero,Nat.div_one] at h
    exact False.elim ((not_lt.mpr (leaf_bounds hr).1) (h ▸ hi))
  | succ j =>
    have split := node_split r j
    unfold left at split
    refine ⟨trail r j,?_⟩
    rw [next,turn_bit]
    by_cases odd : node r j % 2 = 1
    · exact .inr ⟨by simp [odd],⟨r,hr,j,by omega,by omega,rfl⟩⟩
    exact .inl ⟨by simp [odd],⟨r,hr,j,by omega,by omega,rfl⟩⟩

theorem TipRoute.first (hr : r < 412) :
    TipRoute (if (route r).1 then 3 else 2) (route r).2 := by
  refine ⟨r,hr,top r,le_rfl,?_,by rw [route_eq hr]⟩
  rw [root_index hr,route_top r hr]
  by_cases split : r < 256 <;> simp [split]

theorem TipRoute.row (a : TipRoute i bs) (hi : i ≤ 3) :
    ∃ r < 412, (if (route r).1 then 3 else 2) = i ∧ (route r).2 = bs := by
  obtain ⟨r,hr,j,hj,h,rfl⟩ := a
  have last : j = top r := by
    by_contra earlier
    have low := (node_bounds hr (by omega : j+1 ≤ top r)).1
    have split := node_split r j
    unfold left at split
    omega
  subst j
  refine ⟨r,hr,?_,by rw [route_eq hr]⟩
  rw [← h,root_index hr,route_top r hr]
  by_cases split : r < 256 <;> simp [split]

#print axioms TipRoute.tip
#print axioms TipRoute.parent
#print axioms TipRoute.step
#print axioms TipRoute.first
#print axioms TipRoute.row
end Alias29.U2752.Signer.Scan.HT3.Opening
