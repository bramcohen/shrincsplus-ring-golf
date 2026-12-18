import Uniform2754OutsideTripleMajorGrid
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Major
open Contacts Batch Cover _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

def stage (c : Fin 4) : ℕ := ![4,5,6,5] c

theorem stage_bounds (c : Fin 4) : 4 ≤ stage c ∧ stage c ≤ 9 := by
  fin_cases c <;> decide

def offset (b : Fin 17) : ℤ := if b.val=0 then 1 else if b.val=16 then -1 else 0
def position (b : Fin 17) (c : Fin 4) : ℤ :=
  ![(b.val:ℤ),2*b.val,4*b.val+offset b,2*b.val+offset b] c

theorem start16 (b : Fin 17) : grid16.start b =
    if b.val=0 then 0 else if b.val=16 then 992 else 64*b.val-16 := by
  fin_cases b <;> decide +kernel

theorem menu (b : Fin 17) (i : ℕ) (x : ℤ) (l : 4 ≤ i) (u : i < 10)
    (paid : max (grid16.start b) ((2*x-1)*size (10-i-1)) + 12 ≤
      min (grid16.start b + 32) ((2*x+1)*size (10-i-1))) :
    ∃ c : Fin 4, i=stage c ∧ x=position b c := by
  rw [start16] at paid
  have p : (i=4 ∧ x=b.val) ∨ (i=5 ∧ x=2*b.val) ∨
      (i=6 ∧ x=4*b.val+offset b) ∨ (i=5 ∧ x=2*b.val+offset b) := by
    unfold offset
    interval_cases i <;> norm_num [size] at paid ⊢ <;>
      split_ifs at paid ⊢ <;> omega
  rcases p with h|h|h|h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩
  exact ⟨3,h⟩

#print axioms menu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Major
