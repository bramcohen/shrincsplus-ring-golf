import Alias29PinWeightData
import Alias29PinSix
namespace Short2755.Primary.RootGame.Alias29.Reentry.Cover
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 1700000
set_option maxRecDepth 14000
def endCount (n : ℕ) := if n ≤ 4 then smallCount n else if n=5 then 27 else if n=6 then 84 else
  4^n*280000/denom
theorem weights {h : ℕ} (l : 1 ≤ h) (u : h ≤ 8) : ∃ z, check h z := by
  interval_cases h
  · exact ⟨_,check1⟩
  · exact ⟨_,check2⟩
  · exact ⟨_,check3⟩
  · exact ⟨_,check4⟩
  · exact ⟨_,check5⟩
  · exact ⟨_,check6⟩
  · exact ⟨_,check7⟩
  · exact ⟨_,check8⟩
theorem countBound {h : ℕ} (l : 1 ≤ h) (u : h ≤ 8) (n : ℕ) :
    (lastRoutes h n).length ≤ endCount n := by
  obtain ⟨b,rfl⟩ : ∃ b : Fin 8, h=b.val+1 := ⟨⟨h-1,by omega⟩,by simp;omega⟩
  unfold endCount
  split
  · exact smallCounts b ⟨n,by omega⟩
  split
  · subst n;exact fiveCounts b
  split
  · subst n;exact sixCounts b
  obtain ⟨Z,e⟩ := weights l u
  rw [lastRoutes,if_neg (show n ≠ 1 by omega),List.nil_append,List.length_map]
  exact (Nat.le_div_iff_mul_le (by decide : 0 < denom)).mpr
    (routeMass e n _ _ _ le_rfl (by have := size_pos (b.val+1);omega) e.1)
#print axioms countBound
end Short2755.Primary.RootGame.Alias29.Reentry.Cover
