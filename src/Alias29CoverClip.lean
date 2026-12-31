import Alias29CoverGap
namespace Short2755.Primary.RootGame.Alias29.Reentry.Cover.Band
set_option maxHeartbeats 1400000
variable {α : Type} (D : Band α)
def clip (b : ℤ) : Band α := ⟨D.left,fun x => min b (D.right x),D.allowed⟩
theorem orRun (N d : ℤ) (hd : 0≤d) (hn : d≤N) (base : ∀ x, D.allowed x → 0 ≤ D.left x) :
    (∃ xs, (D.clip (N-d)).Trail d (N-d) (-1) 0 xs) ∨ ∃ y, D.hole N y (d+1) := by
  by_cases gap : ∃ y, D.hole N y (d+1)
  · exact Or.inr gap
  left
  apply greedy (start:=0)
  · intro r lo hi
    by_contra h
    apply gap
    refine ⟨r,lo,by omega,by omega,?_⟩
    rintro z l u ⟨x,hx,a,b⟩
    exact h ⟨x,hx,show D.left x ≤ r+d by omega,lt_min hi (l.trans_lt b)⟩
  · exact fun _ _ => min_le_left _ _
  · exact le_rfl
  · omega
  intro x hx l
  change D.left x ≤ -1 at l
  have := base x hx
  omega
#print axioms orRun
end Short2755.Primary.RootGame.Alias29.Reentry.Cover.Band

-- rss41003
