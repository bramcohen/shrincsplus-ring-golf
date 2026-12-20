import Uniform2754HighSourceOrbitFirstReach

/-! The slot rate in the coordinates used by the shared grid. Raw endpoints are
taken before clipping. The denominator saturates at 2048 while the modulus is 2049. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Walk
open _root_.Short2755.Primary.RootGame.Alias29.Geometry

def arcStart (y x : ℤ) (j i : ℕ) :=
  (((2*x-1)*size (10-j)-y)*size i - 1024) % 2049

def arcLength (j i : ℕ) := (2*size (10-j))*size i

private theorem length_eq {j : ℕ} (hj : j ≤ 10) (i : ℕ) :
    size (11+i-j) = arcLength j i := by
  rw [show 11+i-j = (10-j+1)+i by omega,size_add,size_succ]
  rfl

theorem arcFollow (y x : ℤ) {j : ℕ} (hj : j ≤ 10) (i : ℕ) (z : ℤ) :
    canFollow y x j (i,z) ↔ (z-arcStart y x j i)%2049 < arcLength j i := by
  simp only [canFollow,Geometry.reaches,Geometry.same,length_eq hj]
  have eq : size i*y+(1024+z)-arcLength j i*(1024+x) =
      z-(((2*x-1)*size (10-j)-y)*size i-1024)-2049*(size (10-j)*size i) := by
    unfold arcLength
    ring
  unfold arcStart
  constructor
  · rintro ⟨w,lo,hi,e⟩
    omega
  · intro h
    exact ⟨_,Int.emod_nonneg _ (by decide : (2049:ℤ) ≠ 0),h,by omega⟩

theorem followingArc (y x : ℤ) {j : ℕ} (hj : j ≤ 10) (i : ℕ) (z : ℤ) :
    following y x j (i,z) =
      if (z-arcStart y x j i)%2049 < arcLength j i then
        1 / ((min 2048 (arcLength j i) : ℤ) : ℚ) else 0 := by
  have e (a : ℕ) : size (min 11 a) = min 2048 (size a) := by
    have h : size 11 = 2048 := by decide
    rcases le_total 11 a with l|l
    · rw [min_eq_left l,min_eq_left (h ▸ size_mono l),h]
    · rw [min_eq_right l,min_eq_right (h ▸ size_mono l)]
  have d : (2:ℚ)^(min 11 (11+i-j)) = ((min 2048 (arcLength j i) : ℤ) : ℚ) := by
    rw [← length_eq hj,← e]
    simp [size]
  unfold following
  simp only [arcFollow y x hj,d]

#print axioms arcFollow
#print axioms followingArc
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Walk
