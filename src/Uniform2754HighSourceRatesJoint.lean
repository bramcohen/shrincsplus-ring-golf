import Uniform2754HighSourceReturn
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 4000000
instance (s : Shape) (d : ℕ) (w : Weights) : Decidable (covered s d w) := by
  unfold covered
  infer_instance

theorem move (s : Shape) (d : ℕ) (v : Weights) (h : v ∈ window s (d+1)) :
    covered s d v := by
  by_cases a : d<9
  · exact ⟨v,by rw [show window s d=window s (d+1) by cases s <;> interval_cases d <;> rfl]; exact h,le_rfl⟩
  by_cases b : 13≤d
  · exact ⟨v,by simpa only [window,if_pos b,if_pos (by omega : 13≤d+1)] using h,le_rfl⟩
  have e : ∀ w ∈ window s (d+1), covered s d w := by
    cases s <;> interval_cases d <;> decide
  exact e _ h

theorem earlier {s : Shape} {d j : ℕ} {w : Weights} (h : j≤d) (e : covered s d w) :
    covered s j w := by
  induction h with
  | refl => exact e
  | @step k _ ih =>
    obtain ⟨v,m,l⟩ := e
    obtain ⟨z,g,q⟩ := move s k v m
    exact ih ⟨z,g,l.trans q⟩

def allowed (s : Shape) (d : ℕ) (p : ℤ) (w : Weights) :=
  if d<9 then w=(0,0,0)
  else if d=9 then w ≤ (2^(2+s.a),0,0)
  else if d≤11 then present s d p w
  else if d=12 then w ≤ late s else w ≤ (1,1,1)

theorem envelope {s : Shape} {d j : ℕ} {p : ℤ} {w : Weights}
    (h : j≤d) (e : allowed s d p w) : covered s j w := by
  unfold allowed at e
  split at e
  next t =>
    subst w
    exact earlier (by omega : j≤9) (by cases s <;> decide)
  apply earlier h
  split at e
  next t =>
    subst d
    obtain ⟨v,m,l⟩ : covered s 9 (2^(2+s.a),0,0) := by cases s <;> decide
    exact ⟨_,m,e.trans l⟩
  split at e
  next t => exact pointMenus s d (by omega) t p w e
  split at e
  next t =>
    subst d
    exact ⟨late s,by simp [window],e⟩
  exact ⟨(1,1,1),by simp [window,show d≥13 by omega],e⟩
#print axioms envelope
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
