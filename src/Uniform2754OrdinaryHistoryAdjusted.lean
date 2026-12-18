import Uniform2754OrdinaryHistoryBudget
import Uniform2754OrdinaryShiftRoster
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness
open Contacts Cover Finset Paired Paths Ordinary2754
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
variable {H : Type} [Fintype H] [DecidableEq H] {a : H → Path} {w : Path} {d : Fin 4}
  {r : H → Choice} {b : H → Run} {q z : ℕ}

theorem adjustedRoster (hq : Fintype.card H ≤ q) (v : Wave.valid q z)
    (e : possible a w d) (hx : ∀ i,Choice.Matches (a i) w 28 (r i))
    (prior : ∀ i,before (r i) d) (hy : ∀ i,Models (a i) w 32 (b i)) :
    (∃ s : H → ℕ, Second.need q z (28+d.val+1) 512 - (∑ i,withheld d (r i)) ≤
      ∑ i ∈ openOwners r b,s i ∧
      ∀ i,0 < s i → ∃ j,1 ≤ j ∧ j ≤ 8 ∧ ∃ x,markAt (a i) w (28+d.val) j x ∧
        x < size j ∧ s i = Wave.amount 512 10 j x - 2) ∨
    (∃ h ∈ openOwners r b,markAt (a h) w (28+d.val) 0 0 ∧ ∃ s : H → ℕ,
      256-Wave.window q z (36-(28+d.val+1)) 256-q*2 - (∑ i,withheld d (r i)) ≤
        ∑ i ∈ (openOwners r b).erase h,s i ∧
      ∀ i,0 < s i → i ≠ h ∧ ∃ j,1 ≤ j ∧ j ≤ 8 ∧ ∃ x,markAt (a i) w (28+d.val) j x ∧
        0 < x ∧ x < size j ∧ s i = Second.fee j x - 2) := by
  rcases Second.obtainRoster hq v e with ⟨s,pay,hit⟩|⟨h,root,s,pay,hit⟩
  · refine Or.inl ⟨s,availableCredit hx prior hy pay ?_,hit⟩
    intro i hi
    obtain ⟨j,_,u,x,m,bx,eq⟩ := hit i hi
    exact ⟨j,u,x,m,bx,512,eq.le⟩
  have mem := rootOpen root (hx h) (prior h) (hy h)
  have zero : s h=0 := Nat.eq_zero_of_not_pos fun t => (hit h t).1 rfl
  refine Or.inr ⟨h,mem,root,s,?_,hit⟩
  suffices g : 256-Wave.window q z (36-(28+d.val+1)) 256-q*2 - (∑ i,withheld d (r i)) ≤
      ∑ i ∈ openOwners r b,s i by
    rw [←add_sum_erase _ _ mem,zero,zero_add] at g
    exact g
  refine availableCredit hx prior hy pay ?_
  intro i hi
  obtain ⟨j,_,u,x,m,_,bx,eq⟩ := (hit i hi).2
  refine ⟨j,u,x,m,bx,768,?_⟩
  rw [eq]
  apply Nat.sub_le_sub_right
  unfold Second.fee Wave.amount
  dsimp only
  omega

#print axioms adjustedRoster
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness
