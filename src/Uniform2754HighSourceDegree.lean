import Uniform2754HighSourcePacked
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Joint
open Finset
noncomputable section
set_option maxHeartbeats 2000000

def degreeThree (P : Grid) : Grid := fun h d i j =>
  if i+j ≤ 3 then P h d i j else
  match i,j with
  | 0,0 => P h d 0 0
  | a+1,0 => ((h-a:ℕ):ℚ)*P h d a 0
  | 0,b+1 => ((h-b:ℕ):ℚ)*P h d 0 b
  | a+1,b+1 => ((h-(a+b+1):ℕ):ℚ)*min (P h d a (b+1)) (P h d (a+1) b)

theorem degreeSafe (s : Stream) (ok : ∀ h d, fits (s h d) h)
    (x : Grant) (u : x.ok) (lag r f d : ℕ) :
    value (packed s) x lag r f d ≤ value (degreeThree (packed s)) x lag r f d := by
  apply valueMono x u lag r f d
  intro h y i j _
  unfold degreeThree
  split
  · exact le_rfl
  cases i with
  | zero =>
    cases j with
    | zero => exact le_rfl
    | succ b => simpa [packed] using (gridStep (ok h y) 0 b).2
  | succ a =>
    cases j with
    | zero => simpa [packed] using (gridStep (ok h y) a 0).1
    | succ b => exact compress (ok h y) a b

theorem noExtra (P : Grid) (x : Grant) (b : x.B=0) (c : x.C=0)
    (lag r f d : ℕ) : value (degreeThree P) x lag r f d = value P x lag r f d := by
  unfold value
  apply sum_congr rfl
  intro z m
  have u := (by decide : ∀ a ∈ terms, a.1+a.2.1 ≤ 3) z (List.mem_toFinset.mp m)
  simp only [term,b,c,zero_mul,add_zero]
  simp only [degreeThree,if_pos u]
#print axioms degreeSafe
#print axioms noExtra
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Joint
