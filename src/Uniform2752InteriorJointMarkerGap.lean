/-! JointMarkerFrame2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History.Sites
set_option autoImplicit false
theorem closeMod {x y : Int} (e : x%2049 = y%2049) (lo : y-2049 < x) (hi : x < y+2049) : x = y := by
  have q : (x-y)%2049 = 0 := by rw [Int.sub_emod,e,Int.sub_self]; decide
  omega
theorem markerGap (m X Y Z x p : Int) (b c d : Bool)
    (pos : 0 < m) (small : 4*m ≤ 512) (xl : 0 ≤ x) (xh : x ≤ m)
    (pl : 0 ≤ p) (ph : p < m)
    (e : (X+3*m*(!b).toNat+(1024+x))%2049 = Y%2049)
    (f : (X+m*(2*(b.toNat:Int)+c.toNat)+p)%2049 = Z%2049) :
    Y ≠ Z ∧ Y%2049 ≠ (Z+1024+d.toNat)%2049 ∧
      ∃ v : Int, 0 ≤ v ∧ v ≤ 4*m ∧ (X+(1024+v))%2049 = Y%2049 := by
  have bit := Bool.toNat_le d
  have low : 0 ≤ 3*m*(!b).toNat+x := by cases b <;> simp <;> omega
  have high : 3*m*(!b).toNat+x ≤ 4*m := by cases b <;> simp <;> omega
  have l : 0 ≤ m*(2*(b.toNat:Int)+c.toNat)+p := by cases b <;> cases c <;> simp <;> omega
  have h : m*(2*(b.toNat:Int)+c.toNat)+p < 4*m := by cases b <;> cases c <;> simp <;> omega
  refine ⟨?_,?_,3*m*(!b).toNat+x,low,high,?_⟩
  · intro eq
    subst Z
    have := closeMod (e.trans f.symm) (by omega) (by omega)
    omega
  · intro eq
    rw [Int.add_assoc Z,Int.add_emod Z,← f,← Int.add_emod] at eq
    have g := closeMod (e.trans eq) (by omega) (by omega)
    cases b <;> cases c <;> simp at g <;> omega
  · rw [← e,show X+(1024+(3*m*(!b).toNat+x)) = X+3*m*(!b).toNat+(1024+x) by omega]
#print axioms closeMod
#print axioms markerGap

end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History.Sites
